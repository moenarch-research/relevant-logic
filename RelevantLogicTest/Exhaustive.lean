/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Mathlib.Data.Fintype.Pi
import RelevantLogic

/-! Computations over all values of Belnap's matrix and over all valuations of small frames. -/

namespace RelevantLogicTest

open RelevantLogic Scheme

abbrev p : Formula (Fin 2) := .atom 0
abbrev q : Formula (Fin 2) := .atom 1

/-! ### Belnap's matrix -/

/-- Whether a formula with two atoms is designated under all 64 assignments. -/
def matrixValid (φ : Formula (Fin 2)) : Bool :=
  decide (∀ x y : Belnap, (φ.belnap ![x, y]).designated)

-- Schemes of R, and some of its theorems.
example : ∀ s : Scheme, s ≠ mingle → s ≠ weakening → matrixValid (s.inst p q p) := by
  intro s h₁ h₂
  cases s <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | decide
example : matrixValid (∼(p ⋏ q) ⇒ ∼p ⋎ ∼q) ∧ matrixValid ((p ⇒ q) ⇒ ∼p ⋎ q) := by decide

-- Paradoxes and other formulas that R does not have.
example : matrixValid (p ⇒ q ⇒ p) = false := by decide
example : matrixValid (p ⇒ q ⇒ q) = false := by decide
example : matrixValid (p ⇒ p ⇒ p) = false := by decide
example : matrixValid (p ⋏ ∼p ⇒ q) = false := by decide
example : matrixValid (p ⇒ q ⋎ ∼q) = false := by decide
example : matrixValid ((p ⋎ q) ⋏ ∼p ⇒ q) = false := by decide
example : matrixValid (∼p ⋎ q ⇒ (p ⇒ q)) = false := by decide
example : matrixValid ((p ⇒ q) ⋎ (q ⇒ p)) = false := by decide
example : matrixValid (((p ⇒ q) ⇒ p) ⇒ p) = false := by decide

/-- The order of the matrix, with `x ≤ y` if `x ⇒ y` is designated. Conjunction and disjunction are
meet and join in this order, and negation reverses it. -/
example : let le := fun x y : Belnap => (x.imp y).designated
    (∀ x y z, (le z (x.conj y) ↔ le z x ∧ le z y) ∧ (le (x.disj y) z ↔ le x z ∧ le y z)) ∧
    (∀ x y, le x y → le y x → x = y) ∧ (∀ x y, le x y ↔ le y.neg x.neg) := by decide

/-- Belnap's matrix is the algebra of sets of points of a frame with three points. The point 0 is
the base point, the star exchanges 1 and 2, and `+0`, `-1`, `-2` are the three singletons. If the
points 0, 1, 2 are read as the relations `=`, `<`, `>` between rational numbers, then `R a b c` says
that `c` is contained in the composition of `a` and `b`. So the matrix is the algebra of the eight
unions of these relations, as in R. L. Kramer and R. D. Maddux, *Relation algebras of Sugihara,
Belnap, Meyer, and Church* (arXiv:1901.01555). -/
example : let R : Fin 3 → Fin 3 → Fin 3 → Bool := fun a b c => decide ((a, b, c) ∈
      [((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)), (0, 1, 1), (0, 2, 2), (1, 0, 1), (1, 1, 1),
        (1, 2, 0), (1, 2, 1), (1, 2, 2), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 2)])
    let star : Fin 3 → Fin 3 := ![0, 2, 1]
    let points : Belnap → Fin 3 → Bool
      | .m3 => ![false, false, false]
      | .m2 => ![false, false, true]
      | .m1 => ![false, true, false]
      | .m0 => ![false, true, true]
      | .p0 => ![true, false, false]
      | .p1 => ![true, true, false]
      | .p2 => ![true, false, true]
      | .p3 => ![true, true, true]
    ∀ x y : Belnap, x.designated = points x 0 ∧ ∀ a, points x.neg a = !points x (star a) ∧
      points (x.conj y) a = (points x a && points y a) ∧
      points (x.disj y) a = (points x a || points y a) ∧
      (points (x.imp y) a = true ↔ ∀ b c, R a b c → points x b → points y c) := by decide

/-! ### Frames -/

/-- Validity on `paradoxFrame`, by running through all valuations of two atoms. -/
def paradoxValid (φ : Formula (Fin 2)) : Bool :=
  decide (∀ p₀ p₁ q₀ q₁, paradoxFrame.Holds (paradoxValuation p₀ p₁ q₀ q₁) false φ)

-- Soundness, computed: this frame validates all schemes but weakening.
example : ∀ s : Scheme, (paradoxValid (s.inst p q p) = true ↔ s ≠ weakening) := by
  intro s; cases s <;> decide

-- Formulas refuted by this frame, and some that it does not refute.
example : [p ⇒ q ⇒ p, p ⇒ q ⇒ q, p ⋏ ∼p ⇒ q, p ⇒ q ⋎ ∼q, (p ⋎ q) ⋏ ∼p ⇒ q].map paradoxValid =
    [false, false, false, false, false] := by decide
example : [p ⇒ p, p ⇒ p ⇒ p, p ⋎ ∼p, (p ⇒ q) ⋎ (q ⇒ p), p ⋏ ∼p ⇒ q ⋎ ∼q].map paradoxValid =
    [true, true, true, true, true] := by decide

/-- The conditions of the schemes on each of the frames, in the order prefixing, suffixing,
contraction, assertion, permutation, contraposition, reductio, excluded middle, conjunctive
assertion, mingle, weakening. -/
def profile {W : Type} [Fintype W] [DecidableEq W] (F : Frame W) [∀ a b c, Decidable (F.R a b c)] :
    List Bool :=
  [prefixing, suffixing, contraction, assertion, permutation, contraposition, reductio,
    excludedMiddle, conjunctiveAssertion, mingle, weakening].map fun s => decide (s.Condition F)

example : profile paradoxFrame =
    [true, true, true, true, true, true, true, true, true, true, false] := by decide
example : profile mingleFrame =
    [true, true, true, true, true, true, true, true, true, false, false] := by decide
example : profile contractionFrame =
    [true, true, false, true, true, true, false, false, false, true, true] := by decide
example : profile contrapositionFrame =
    [true, true, true, true, true, false, true, true, true, true, false] := by decide
example : profile assertionFrame =
    [true, true, true, false, false, true, true, true, true, true, false] := by decide
example : profile basicFrame = List.replicate 11 false := by decide

/-- All valuations of two atoms on `basicFrame`, whose order is equality. -/
def basicValuation (v : Bool → Fin 2 → Bool) : basicFrame.Valuation (Fin 2) where
  holds a p := v a p = true
  mono {a b p} h := by
    obtain rfl : a = b := h
    exact id

instance (v : Bool → Fin 2 → Bool) (a : Bool) (p : Fin 2) :
    Decidable ((basicValuation v).holds a p) := inferInstanceAs (Decidable (v a p = true))

-- The axioms of B hold on `basicFrame`, and none of the schemes with two letters does.
example : ∀ v, basicFrame.Holds (basicValuation v) false (p ⋏ (q ⋎ p) ⇒ p ⋏ q ⋎ p ⋏ p) ∧
    basicFrame.Holds (basicValuation v) false (∼∼p ⇒ p) ∧
    basicFrame.Holds (basicValuation v) false ((p ⇒ q) ⋏ (p ⇒ p) ⇒ (p ⇒ q ⋏ p)) := by decide
example : ∀ s ∈ [contraction, assertion, contraposition, reductio, excludedMiddle,
    conjunctiveAssertion, mingle, weakening],
    ∃ v, ¬ basicFrame.Holds (basicValuation v) false (s.inst p q p) := by decide

end RelevantLogicTest
