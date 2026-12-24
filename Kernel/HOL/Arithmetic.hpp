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
 * @file Arithmetic.hpp
 * TPTP arithmetic ($int, $rat, $real and the $sum ... $greatereq family) in THF.
 *
 * Representation invariant established by HOL::arith::convert:
 *  - an arithmetic *function* never heads an application chain. A fully applied
 *    occurrence becomes the ordinary first-order interpreted term $sum(a, b); a
 *    partial (or bare) occurrence is eta-expanded, $sum @ 1 ~> ^[Y]: $sum(1, Y);
 *  - an arithmetic *predicate* fully applied in formula position becomes an
 *    interpreted literal $less(a, b); anywhere else (as a value, or applied inside
 *    a term) it stays a curried proxy constant, tied to the interpreted predicate
 *    by a bridge axiom  ![X,Y]: ((proxy @ X @ Y) <=> $less(X, Y)).
 *
 * While parsing, an overloaded symbol is first a "pending" marker; it is resolved
 * to a sort-specific proxy constant once the sort of its first argument (or the
 * sort expected for it) is known.
 */

#ifndef __HOL_Arithmetic__
#define __HOL_Arithmetic__

#include <string>

#include "Forwards.hpp"
#include "Kernel/Term.hpp"
#include "Lib/Stack.hpp"

namespace HOL::arith {

using namespace Kernel;

/** Is @b name a TPTP arithmetic symbol (function or predicate) supported in THF? */
bool isArithName(const std::string& name);

/** The pending marker for the arithmetic symbol @b name (see isArithName). */
TermList pendingMarker(const std::string& name);
bool isPendingMarker(TermList t);
/** Is @b functor the symbol of a pending marker? */
bool isPendingMarkerSymbol(unsigned functor);
std::string pendingName(TermList t);

/**
 * Resolve a pending marker: @b argSort is the sort of the symbol's first argument.
 * Returns the sort-specific curried proxy constant. Raises a user error if the
 * symbol is not defined for that sort.
 */
TermList resolve(TermList marker, TermList argSort);

/** Is @b functor one of the curried proxy constants created by resolve()? */
bool isProxy(unsigned functor);
/** The TPTP name ("$sum", ...) of a proxy constant, for printing. */
std::string proxyTptpName(unsigned functor);

/**
 * Establish the representation invariant (see the file comment) in a parsed
 * THF formula. Bridge axioms needed for predicate proxies that remain in term
 * position, and not handed out before, are appended to @b bridges.
 * Raises a user error for a pending marker whose sort could not be determined.
 * Variables introduced by eta-expansion are numbered from @b firstFreshVar,
 * which must exceed every variable of @b f.
 */
Formula* convert(Formula* f, Lib::Stack<Formula*>& bridges, unsigned firstFreshVar);

/**
 * The curried proxy application (proxy @ a1 @ ... @ an) standing for the interpreted
 * arithmetic atom @b lit (positive form; @b args already converted), for when a literal
 * has to become a $o term (lambda conversion of a formula, lazy clausification).
 * Creates the proxy if needed; its bridge axiom exists if the predicate occurred in the
 * input (see convert), otherwise the term is merely uninterpreted (sound).
 */
TermList proxyApplication(const Literal* lit, const Lib::Stack<TermList>& args);

/** Has any arithmetic symbol been seen in THF input? */
bool used();

} // namespace HOL::arith

#endif // __HOL_Arithmetic__
