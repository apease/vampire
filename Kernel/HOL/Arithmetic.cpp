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
 * @file Arithmetic.cpp
 * TPTP arithmetic in THF; see Arithmetic.hpp for the representation invariant.
 */

#include "Kernel/HOL/Arithmetic.hpp"

#include <map>
#include <set>
#include <vector>

#include "Kernel/Formula.hpp"
#include "Kernel/OperatorType.hpp"
#include "Kernel/Signature.hpp"
#include "Kernel/SortHelper.hpp"
#include "Kernel/Theory.hpp"
#include "Lib/Environment.hpp"
#include "Lib/Exception.hpp"

namespace HOL::arith {

using namespace Lib;

namespace {

/** A TPTP arithmetic symbol; an interpretation is Theory::INVALID_INTERPRETATION
 *  for a sort on which the symbol is not defined. */
struct Entry {
  const char* name;
  bool predicate;
  Interpretation onInt, onRat, onReal;
};

const Interpretation NONE = Theory::INVALID_INTERPRETATION;

const std::vector<Entry>& table()
{
  static const std::vector<Entry> t = {
    {"$sum",        false, Theory::INT_PLUS,        Theory::RAT_PLUS,        Theory::REAL_PLUS},
    {"$difference", false, Theory::INT_MINUS,       Theory::RAT_MINUS,       Theory::REAL_MINUS},
    {"$product",    false, Theory::INT_MULTIPLY,    Theory::RAT_MULTIPLY,    Theory::REAL_MULTIPLY},
    {"$quotient",   false, NONE,                    Theory::RAT_QUOTIENT,    Theory::REAL_QUOTIENT},
    {"$quotient_e", false, Theory::INT_QUOTIENT_E,  Theory::RAT_QUOTIENT_E,  Theory::REAL_QUOTIENT_E},
    {"$quotient_t", false, Theory::INT_QUOTIENT_T,  Theory::RAT_QUOTIENT_T,  Theory::REAL_QUOTIENT_T},
    {"$quotient_f", false, Theory::INT_QUOTIENT_F,  Theory::RAT_QUOTIENT_F,  Theory::REAL_QUOTIENT_F},
    {"$remainder_e",false, Theory::INT_REMAINDER_E, Theory::RAT_REMAINDER_E, Theory::REAL_REMAINDER_E},
    {"$remainder_t",false, Theory::INT_REMAINDER_T, Theory::RAT_REMAINDER_T, Theory::REAL_REMAINDER_T},
    {"$remainder_f",false, Theory::INT_REMAINDER_F, Theory::RAT_REMAINDER_F, Theory::REAL_REMAINDER_F},
    {"$uminus",     false, Theory::INT_UNARY_MINUS, Theory::RAT_UNARY_MINUS, Theory::REAL_UNARY_MINUS},
    {"$floor",      false, Theory::INT_FLOOR,       Theory::RAT_FLOOR,       Theory::REAL_FLOOR},
    {"$ceiling",    false, Theory::INT_CEILING,     Theory::RAT_CEILING,     Theory::REAL_CEILING},
    {"$truncate",   false, Theory::INT_TRUNCATE,    Theory::RAT_TRUNCATE,    Theory::REAL_TRUNCATE},
    {"$round",      false, Theory::INT_ROUND,       Theory::RAT_ROUND,       Theory::REAL_ROUND},
    {"$to_int",     false, Theory::INT_TO_INT,      Theory::RAT_TO_INT,      Theory::REAL_TO_INT},
    {"$to_rat",     false, Theory::INT_TO_RAT,      Theory::RAT_TO_RAT,      Theory::REAL_TO_RAT},
    {"$to_real",    false, Theory::INT_TO_REAL,     Theory::RAT_TO_REAL,     Theory::REAL_TO_REAL},
    {"$less",       true,  Theory::INT_LESS,        Theory::RAT_LESS,        Theory::REAL_LESS},
    {"$lesseq",     true,  Theory::INT_LESS_EQUAL,  Theory::RAT_LESS_EQUAL,  Theory::REAL_LESS_EQUAL},
    {"$greater",    true,  Theory::INT_GREATER,     Theory::RAT_GREATER,     Theory::REAL_GREATER},
    {"$greatereq",  true,  Theory::INT_GREATER_EQUAL, Theory::RAT_GREATER_EQUAL, Theory::REAL_GREATER_EQUAL},
    {"$is_int",     true,  Theory::INT_IS_INT,      Theory::RAT_IS_INT,      Theory::REAL_IS_INT},
    {"$is_rat",     true,  Theory::INT_IS_RAT,      Theory::RAT_IS_RAT,      Theory::REAL_IS_RAT},
  };
  return t;
}

const Entry* findEntry(const std::string& name)
{
  for (const Entry& e : table()) {
    if (name == e.name) return &e;
  }
  return nullptr;
}

/** A sort-specific curried proxy constant and the interpreted symbol behind it. */
struct ProxyInfo {
  std::string tptpName;
  bool predicate;
  unsigned interpreted;          // first-order interpreted function or predicate
  std::vector<TermList> argSorts;
  TermList resultSort;           // $o for a predicate
  TermList curriedSort;          // argSorts[0] > ... > resultSort
};

std::map<unsigned, std::string> pendingNames;   // marker functor -> TPTP name
std::map<unsigned, ProxyInfo> proxies;           // proxy functor -> info
std::map<std::pair<std::string, unsigned>, unsigned> proxyBySort; // (name, sort functor) -> proxy
std::set<unsigned> bridged;                      // predicate proxies whose bridge axiom was issued
bool anyUse = false;


const ProxyInfo* proxyOf(TermList t)
{
  if (!t.isTerm() || t.term()->isSpecial() || t.term()->arity() != 0) return nullptr;
  auto it = proxies.find(t.term()->functor());
  return it == proxies.end() ? nullptr : &it->second;
}

/** One layer of an application chain: app(s1, s2, <lhs>, arg). */
struct Layer { TermList s1, s2, arg; };

/** Split t into head and layers, innermost (first argument) first. */
TermList unfoldApp(TermList t, std::vector<Layer>& layers)
{
  layers.clear();
  while (t.isTerm() && !t.term()->isSpecial() && t.isApplication()) {
    const Term* a = t.term();
    layers.push_back({*a->nthArgument(0), *a->nthArgument(1), *a->nthArgument(3)});
    t = *a->nthArgument(2);
  }
  std::reverse(layers.begin(), layers.end());
  return t;
}

TermList mkApp(TermList s1, TermList s2, TermList lhs, TermList rhs)
{
  return TermList(Term::create(env.signature->getApp(), {s1, s2, lhs, rhs}));
}

/** proxy @ X1 @ ... @ Xn as a term, together with the variables used. */
TermList proxyChain(unsigned proxy, const ProxyInfo& p, const std::vector<TermList>& args)
{
  TermList cur = TermList(Term::createConstant(proxy));
  TermList sort = p.curriedSort;
  for (TermList a : args) {
    ASS(sort.isArrowSort());
    TermList s1 = *sort.term()->nthArgument(0);
    TermList s2 = *sort.term()->nthArgument(1);
    cur = mkApp(s1, s2, cur, a);
    sort = s2;
  }
  return cur;
}

void bridgeAxiom(unsigned proxy, const ProxyInfo& p, Stack<Formula*>& bridges)
{
  if (!bridged.insert(proxy).second) return;
  std::vector<TermList> xs;
  VSList* vars = VSList::empty();
  // the bridge axiom is a unit of its own: its variables start at 0
  for (unsigned i = p.argSorts.size(); i-- > 0;) {
    unsigned v = i;
    vars = VSList::cons(std::make_pair(v, p.argSorts[i]), vars);
  }
  for (VSList* vs = vars; vs; vs = vs->tail()) xs.push_back(TermList::var(vs->head().first));
  TermList chain = proxyChain(proxy, p, xs);
  const Literal* lit = Literal::create(p.interpreted, xs.size(), true, xs.data());
  Formula* body = new BinaryFormula(IFF, new BoolTermFormula(chain), new AtomicFormula(lit));
  bridges.push(new QuantifiedFormula(FORALL, vars, body));
}

class Converter {
public:
  Converter(Stack<Formula*>& bridges, unsigned firstFreshVar)
    : _bridges(bridges), _nextVar(firstFreshVar) {}

  Formula* form(Formula* f)
  {
    switch (f->connective()) {
      case LITERAL: {
        const Literal* lit = f->literal();
        bool flip = static_cast<AtomicFormula*>(f)->flipForPrinting;
        if (lit->isEquality()) {
          TermList a = term(*lit->nthArgument(0));
          TermList b = term(*lit->nthArgument(1));
          if (a == *lit->nthArgument(0) && b == *lit->nthArgument(1)) return f;
          return new AtomicFormula(Literal::createEquality(lit->polarity(), a, b,
                                     SortHelper::getEqualityArgumentSort(lit)), flip);
        }
        std::vector<TermList> args;
        bool changed = false;
        for (unsigned i = 0; i < lit->arity(); i++) {
          args.push_back(term(*lit->nthArgument(i)));
          changed = changed || args.back() != *lit->nthArgument(i);
        }
        if (!changed) return f;
        return new AtomicFormula(Literal::create(lit, args.data()), flip);
      }
      case AND:
      case OR: {
        FormulaList* res = FormulaList::empty();
        FormulaList::Iterator it(f->args());
        Stack<Formula*> parts;
        while (it.hasNext()) parts.push(form(it.next()));
        while (parts.isNonEmpty()) res = FormulaList::cons(parts.pop(), res);
        return new JunctionFormula(f->connective(), res);
      }
      case IMP:
      case IFF:
      case XOR:
        return new BinaryFormula(f->connective(), form(f->left()), form(f->right()));
      case NOT:
        return new NegatedFormula(form(f->uarg()));
      case FORALL:
      case EXISTS:
        return new QuantifiedFormula(f->connective(), f->vars(), form(f->qarg()));
      case BOOL_TERM: {
        TermList t = f->getBooleanTerm();
        std::vector<Layer> layers;
        TermList head = unfoldApp(t, layers);
        // only at formula level: a formula nested in a term (a lambda body, a formula
        // argument) becomes a $o term later (HOL::convert), which expects equations,
        // so there the predicate stays a proxy application
        const ProxyInfo* p = _termDepth == 0 ? proxyOf(head) : nullptr;
        if (p) {
          if (p->predicate && layers.size() == p->argSorts.size()) {
            // the bridge axiom is issued here too: preprocessing may later need to turn
            // this literal back into a $o term (lazy clausification), as the proxy
            bridgeAxiom(head.term()->functor(), *p, _bridges);
            std::vector<TermList> args;
            for (auto& l : layers) args.push_back(term(l.arg));
            return new AtomicFormula(Literal::create(p->interpreted, args.size(), true, args.data()));
          }
        }
        TermList c = term(t);
        return c == t ? f : BoolTermFormula::create(c);
      }
      default:
        return f;
    }
  }

  TermList term(TermList t)
  {
    if (t.isVar()) return t;
    const Term* tt = t.term();
    if (tt->isSort()) return t;
    if (tt->isSpecial()) {
      DepthGuard guard(_termDepth);
      auto sd = tt->getSpecialData();
      switch (sd->specialFunctor()) {
        case SpecialFunctor::LAMBDA: {
          TermList body = term(sd->getLambdaExp());
          if (body == sd->getLambdaExp()) return t;
          return TermList(Term::createLambda(body, sd->getLambdaVars(), sd->getLambdaExpSort()));
        }
        case SpecialFunctor::FORMULA: {
          Formula* g = form(sd->getFormula());
          return g == sd->getFormula() ? t : TermList(Term::createFormula(g));
        }
        case SpecialFunctor::ITE:
          return TermList(Term::createITE(form(sd->getITECondition()),
                                          term(*tt->nthArgument(0)), term(*tt->nthArgument(1)),
                                          sd->getSort()));
        default:
          return t;
      }
    }

    std::vector<Layer> layers;
    TermList head = unfoldApp(t, layers);
    if (isPendingMarker(head)) {
      USER_ERROR("cannot determine the numeric sort of " + pendingName(head) +
                 "; apply it to an argument or use it where its type is fixed");
    }
    for (auto& l : layers) l.arg = term(l.arg);

    if (const ProxyInfo* p = proxyOf(head)) {
      unsigned proxy = head.term()->functor();
      if (!p->predicate) {
        std::vector<TermList> args;
        for (auto& l : layers) args.push_back(l.arg);
        unsigned n = args.size();
        unsigned k = p->argSorts.size();
        ASS_LE(n, k);
        VSList* vars = VSList::empty();
        std::vector<TermList> fresh;
        for (unsigned i = k; i-- > n;) {
          unsigned v = _nextVar++;
          vars = VSList::cons(std::make_pair(v, p->argSorts[i]), vars);
        }
        for (VSList* vs = vars; vs; vs = vs->tail()) args.push_back(TermList::var(vs->head().first));
        TermList body(Term::create(p->interpreted, k, args.data()));
        if (n == k) return body;
        return TermList(Term::createLambda(body, vars, p->resultSort));
      }
      // a predicate in term position stays a proxy; the bridge axiom interprets it
      bridgeAxiom(proxy, *p, _bridges);
    } else if (layers.empty()) {
      return t;
    } else {
      head = term(head);
    }
    TermList cur = head;
    for (auto& l : layers) cur = mkApp(l.s1, l.s2, cur, l.arg);
    return cur;
  }

private:
  Stack<Formula*>& _bridges;
  unsigned _nextVar; // fresh variables for eta-expansion
  unsigned _termDepth = 0; // > 0 inside a special term (lambda, formula as term, ite)

  struct DepthGuard {
    unsigned& d;
    explicit DepthGuard(unsigned& depth) : d(depth) { d++; }
    ~DepthGuard() { d--; }
  };
};

} // anonymous namespace

bool isArithName(const std::string& name)
{
  return findEntry(name) != nullptr;
}

TermList pendingMarker(const std::string& name)
{
  ASS(isArithName(name));
  anyUse = true;
  bool added = false;
  unsigned f = env.signature->addFunction("vARITH_pending" + name,
                 OperatorType::getConstantsType(AtomicSort::defaultSort()), added)->number();
  pendingNames[f] = name;
  return TermList(Term::createConstant(f));
}

bool isPendingMarker(TermList t)
{
  return t.isTerm() && !t.term()->isSpecial() && t.term()->arity() == 0 &&
         pendingNames.count(t.term()->functor());
}

bool isPendingMarkerSymbol(unsigned functor)
{
  return pendingNames.count(functor);
}

std::string pendingName(TermList t)
{
  ASS(isPendingMarker(t));
  return pendingNames[t.term()->functor()];
}

TermList resolve(TermList marker, TermList argSort)
{
  std::string name = pendingName(marker);
  const Entry* e = findEntry(name);
  ASS(e);

  Interpretation itp = NONE;
  std::string sortName;
  if (argSort == AtomicSort::intSort())           { itp = e->onInt;  sortName = "int"; }
  else if (argSort == AtomicSort::rationalSort()) { itp = e->onRat;  sortName = "rat"; }
  else if (argSort == AtomicSort::realSort())     { itp = e->onReal; sortName = "real"; }
  if (itp == NONE) {
    USER_ERROR("The arithmetic symbol " + name + " is applied to an argument of sort " +
               argSort.toString() + ", for which it is not defined");
  }

  auto key = std::make_pair(name, argSort.term()->functor());
  auto known = proxyBySort.find(key);
  if (known != proxyBySort.end()) return TermList(Term::createConstant(known->second));

  OperatorType* ot = Theory::getOperatorType(itp);
  ProxyInfo p;
  p.tptpName = name;
  p.predicate = e->predicate;
  for (unsigned i = 0; i < ot->arity(); i++) p.argSorts.push_back(ot->arg(i));
  p.resultSort = e->predicate ? AtomicSort::boolSort() : ot->result();
  p.curriedSort = p.resultSort;
  for (unsigned i = p.argSorts.size(); i-- > 0;) {
    p.curriedSort = AtomicSort::arrowSort(p.argSorts[i], p.curriedSort);
  }
  p.interpreted = e->predicate ? env.signature->addInterpretedPredicate(itp, name)
                               : env.signature->addInterpretedFunction(itp, name);

  bool added = false;
  unsigned proxy = env.signature->addFunction("vARITH" + name + "_" + sortName,
                     OperatorType::getConstantsType(p.curriedSort), added)->number();
  proxies[proxy] = p;
  proxyBySort[key] = proxy;
  return TermList(Term::createConstant(proxy));
}

TermList proxyApplication(const Literal* lit, const Stack<TermList>& args)
{
  ASS(!lit->isEquality());
  unsigned pred = lit->functor();
  // a known proxy for this interpreted predicate?
  for (auto& [proxy, p] : proxies) {
    if (p.predicate && p.interpreted == pred) {
      return proxyChain(proxy, p, std::vector<TermList>(args.begin(), args.end()));
    }
  }
  // otherwise create one from the predicate's interpretation and argument sort
  Interpretation itp = theory->interpretPredicate(pred);
  for (const Entry& e : table()) {
    if (!e.predicate) continue;
    TermList sort;
    if (e.onInt == itp) sort = AtomicSort::intSort();
    else if (e.onRat == itp) sort = AtomicSort::rationalSort();
    else if (e.onReal == itp) sort = AtomicSort::realSort();
    else continue;
    TermList proxy = resolve(pendingMarker(e.name), sort);
    unsigned f = proxy.term()->functor();
    return proxyChain(f, proxies[f], std::vector<TermList>(args.begin(), args.end()));
  }
  USER_ERROR("cannot express the arithmetic literal " + lit->toString() + " as a higher-order term");
}

bool isProxy(unsigned functor)
{
  return proxies.count(functor);
}

std::string proxyTptpName(unsigned functor)
{
  ASS(isProxy(functor));
  return proxies[functor].tptpName;
}

Formula* convert(Formula* f, Stack<Formula*>& bridges, unsigned firstFreshVar)
{
  if (!anyUse) return f;
  Converter c(bridges, firstFreshVar);
  return c.form(f);
}

bool used()
{
  return anyUse;
}

} // namespace HOL::arith
