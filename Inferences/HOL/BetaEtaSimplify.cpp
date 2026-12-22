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
 * @file BetaEtaSimplify.cpp
 * Implements class BetaEtaSimplify.
 */

#include "Debug/TimeProfiling.hpp"

#include "Kernel/Term.hpp"
#include "Kernel/Clause.hpp"
#include "Kernel/HOL/HOL.hpp"
#include "Kernel/Inference.hpp"
#include "Kernel/SortHelper.hpp"
#include "BetaEtaSimplify.hpp"

using namespace Lib;
using namespace Kernel;

namespace Inferences {

Clause* BetaEtaSimplify::simplify(Clause* c)
{
  TIME_TRACE("beta eta simplification");
  LiteralStack litStack;
  bool modified = false;

  for (const auto& lit : *c) {
    if (!lit->isEquality()) {
      // an interpreted arithmetic atom $less(a, b): its arguments may contain redexes
      Stack<TermList> args;
      bool changed = false;
      for (unsigned i = 0; i < lit->arity(); i++) {
        TermList a = *lit->nthArgument(i);
        TermList ar = HOL::reduce::betaEtaNF(a);
        changed = changed || ar != a;
        args.push(ar);
      }
      if (changed) {
        modified = true;
        litStack.push(Literal::create(lit, args.begin()));
      } else {
        litStack.push(lit);
      }
      continue;
    }
    auto [lhs,rhs] = lit->eqArgs();

    TermList lhsr = HOL::reduce::betaEtaNF(lhs);
    TermList rhsr = HOL::reduce::betaEtaNF(rhs);

    if (lhs != lhsr || rhs != rhsr) {
      modified = true;
      litStack.push(Literal::createEquality(lit->polarity(), lhsr, rhsr, SortHelper::getEqualityArgumentSort(lit)));
      continue;
    }
    litStack.push(lit);
  }

  if (!modified) {
    return c;
  }
  return Clause::fromStack(litStack, SimplifyingInference1(InferenceRule::BETA_ETA_NORMALIZATION, c));
}

}