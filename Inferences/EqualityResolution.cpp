/*
 * This file is part of the source code of the software program
 * Vampire. It is protected by applicable
 * copyright laws.
 *
 * This source code is distributed under the licence found here
 * https://vprover.github.io/license.html
 * and in the source directory
 */
/**
 * @file EqualityResolution.cpp
 * Implements class EqualityResolution.
 */

#include "Lib/VirtualIterator.hpp"
#include "Lib/Metaiterators.hpp"
#include "Lib/Stack.hpp"

#include "Lib/Environment.hpp"
#include "Shell/Options.hpp"

#include "Kernel/Clause.hpp"
#include "Kernel/HOL/Unifier.hpp"
#include "Kernel/Inference.hpp"
#include "Kernel/RobSubstitution.hpp"
#include "Kernel/Ordering.hpp"
#include "Kernel/LiteralSelector.hpp"
#include "Kernel/UnificationWithAbstraction.hpp"
#include "Kernel/NumTraits.hpp"

#include "Saturation/SaturationAlgorithm.hpp"

#include "EqualityResolution.hpp"

namespace Inferences
{

using namespace Lib;
using namespace Kernel;
using namespace Indexing;
using namespace Saturation;

constexpr unsigned kVarBank = 0;

namespace {

/**
 * Flex isolation (higher-order problems only). A negative arithmetic equation
 * s != t, read as the linear sum  c1*a1 + ... + cn*an = 0  of s - t, may contain a
 * summand ci*ai whose atom ai = F @ x1 ... xm has a variable head F. Then s != t is
 * equivalent to  ai != -(1/ci) * (sum of the other summands)  (for $int only when
 * ci = 1 or -1), and higher-order unification of that pair can solve for F. Without
 * this the flex atom is buried inside a sum (e.g. by ALASCA normalisation,
 * 0 != a + 2 + -1*(F @ a)), and no rule ever binds F.
 * The equivalent pairs are pushed to @b out, except where ai already is s or t.
 */
template<class NumTraits>
void flexIsolations(TermList lhs, TermList rhs, Stack<std::pair<TermList, TermList>>& out)
{
  using C = typename NumTraits::ConstantType;
  Stack<std::pair<C, TermList>> summands; // coefficient, atom (NumTraits::one() for a numeral)

  std::function<void(TermList, C)> collect = [&](TermList t, C k) {
    if (auto n = NumTraits::tryNumeral(t)) {
      summands.push(std::make_pair(k * *n, NumTraits::one()));
    } else if (NumTraits::isAdd(t)) {
      collect(t.term()->termArg(0), k);
      collect(t.term()->termArg(1), k);
    } else if (NumTraits::isMinus(t)) {
      collect(t.term()->termArg(0), -k);
    } else if (auto c = t.isTerm() ? NumTraits::tryLinMul(t.term()->functor()) : Option<C const&>()) {
      collect(t.term()->termArg(0), k * *c);
    } else if (NumTraits::isMul(t) && NumTraits::tryNumeral(t.term()->termArg(0))) {
      collect(t.term()->termArg(1), k * *NumTraits::tryNumeral(t.term()->termArg(0)));
    } else if (NumTraits::isMul(t) && NumTraits::tryNumeral(t.term()->termArg(1))) {
      collect(t.term()->termArg(0), k * *NumTraits::tryNumeral(t.term()->termArg(1)));
    } else {
      summands.push(std::make_pair(k, t));
    }
  };
  collect(lhs, NumTraits::constant(1));
  collect(rhs, NumTraits::constant(-1));

  for (unsigned i = 0; i < summands.size(); i++) {
    auto [c, a] = summands[i];
    if (!a.isTerm() || !a.isApplication() || !a.head().isVar() || a == lhs || a == rhs) {
      continue;
    }
    bool unit = c == NumTraits::constant(1) || c == NumTraits::constant(-1);
    if (!unit && !NumTraits::isFractional()) {
      continue; // k*a = r over $int does not give a = r/k
    }
    Stack<TermList> rest;
    // backwards: NumTraits::sum folds the last one outermost, so the sum reads in summand order
    for (unsigned j = summands.size(); j-- > 0; ) {
      if (j == i) { continue; }
      auto [cj, aj] = summands[j];
      C f;
      if constexpr (std::is_same_v<C, IntegerConstantType>) {
        f = -cj * c; // c is 1 or -1
      } else {
        f = -cj / c;
      }
      if (f != NumTraits::constant(0)) {
        rest.push(NumTraits::mulSimpl(f, aj));
      }
    }
    out.push(std::make_pair(a, NumTraits::sum(arrayIter(rest))));
  }
}

Clause* unifierToClause(Clause* cl, const Literal* lit, AbstractingUnifier* unif, const Ordering* ord)
{
  RStack<const Literal*> resLits;
  const Literal* litAfter = 0;

  if (ord && cl->numSelected() > 1) {
    TIME_TRACE(TimeTrace::LITERAL_ORDER_AFTERCHECK);
    litAfter = unif->subs().apply(lit, kVarBank);
  }

  for (unsigned i = 0; i < cl->length(); i++) {
    auto curr=(*cl)[i];
    if (curr == lit) {
      continue;
    }
    auto currAfter = unif->subs().apply(curr, kVarBank);

    if (litAfter) {
      TIME_TRACE(TimeTrace::LITERAL_ORDER_AFTERCHECK);

      if (i < cl->numSelected() && ord->compare(currAfter,litAfter) == Ordering::GREATER) {
        env.statistics->inferencesBlockedDueToOrderingAftercheck++;
        return nullptr;
      }
    }

    resLits->push(currAfter);
  }

  auto constraints = unif->computeConstraintLiterals();
  resLits->loadFromIterator(constraints->iterFifo());
  auto res = Clause::fromStack(*resLits, GeneratingInference1(InferenceRule::EQUALITY_RESOLUTION, cl));
  if(env.options->proofExtra() == Options::ProofExtra::FULL)
    env.proofExtra.insert(res, new EqualityResolutionExtra(lit));
  return res;
}

}

ClauseIterator EqualityResolution::generateClauses(Clause* premise)
{
  static AbstractingUnifier unif;
  static bool funcExt = _salg.getOptions().functionExtensionality()==Options::FunctionExtensionality::ABSTRACTION;

  return pvi(premise->getSelectedLiteralIterator()
    .filter([](const Literal* l)  {
      // equalities of arrow sort should be first dealt with by NegativeExtensionality
      // equalities with a proxy symbol on either side should be dealt with in CNFOnTheFly
      return l->isEquality() && l->isNegative() && (!funcExt || !l->eqArgSort().isArrowSort()) &&
        (!l->eqArgSort().isBoolSort() || (!l->termArg(0).head().isProxy() && !l->termArg(1).head().isProxy()));
    })
    .flatMap([this,premise](const Literal* lit) {

      AbstractionOracle abstractionOracle(_salg.getOptions().unificationWithAbstraction(), funcExt);

      auto [lhs, rhs] = lit->eqArgs();

      // We only care about non-trivial constraints where the top-symbol of the two literals are the same
      // and therefore a constraint can be created between arguments
      if(lhs.isTerm() && rhs.isTerm() &&
        lhs.term()->functor() != rhs.term()->functor() && !Shell::Options::isHolUwa(_salg.getOptions().unificationWithAbstraction())){
        abstractionOracle = AbstractionOracle(Shell::Options::UnificationWithAbstraction::OFF);
      }

      auto ord = _salg.getOptions().literalMaximalityAftercheck() && _salg.getLiteralSelector().isBGComplete() ? &_salg.getOrdering() : nullptr;

      // flex isolation, see flexIsolations; the conclusions are computed here, before
      // the shared unifier is set up for the literal itself
      Stack<Clause*> isolated;
      if (env.higherOrder()) {
        Stack<std::pair<TermList, TermList>> pairs;
        auto sort = lit->eqArgSort();
        forAnyNumTraits([&](auto n) {
          if (sort != n.sort()) { return false; }
          flexIsolations<decltype(n)>(lhs, rhs, pairs);
          return true;
        });
        for (auto [a, r] : pairs) {
          AbstractingUnifier iso;
          iso.init(abstractionOracle);
          if (!iso.unify(a, kVarBank, r, kVarBank, _salg.getOptions().unificationWithAbstractionFixedPointIteration())) {
            continue;
          }
          for (auto u : iterTraits(HOL::AbstractingWrapper::create(iso, _salg.getOptions().higherOrderUnifDepth(), _salg.getOptions().higherOrderUnifMaxWeight(), funcExt))) {
            if (auto res = unifierToClause(premise, lit, u, ord)) {
              isolated.push(res);
            }
          }
        }
      }

      unif.init(abstractionOracle);
      if (!unif.unify(lhs, kVarBank, rhs, kVarBank, _salg.getOptions().unificationWithAbstractionFixedPointIteration())) {
        return pvi(arrayIter(std::move(isolated)));
      }

      return pvi(concatIters(arrayIter(std::move(isolated)),
        iterTraits(HOL::AbstractingWrapper::create(unif, _salg.getOptions().higherOrderUnifDepth(), _salg.getOptions().higherOrderUnifMaxWeight(), funcExt))
        .map([premise,lit,ord](AbstractingUnifier* unif) {
          return unifierToClause(premise, lit, unif, ord);
        })));
      })
    .filter(NonzeroFn()));
}

}
