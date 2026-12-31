/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import RelevantLogic

/-!
# If the moon is made of cheese, then 2 + 2 = 4

Is this sentence true? In the usual logic of mathematics it is, and for two reasons. “If … then” is
true there whenever the second part is true. It is also true whenever the first part is false. In
everyday life most people would say that the sentence is wrong or that it makes no sense: the cheese
has nothing to do with the sum.

Lean uses the usual logic. The proof takes the premise and throws it away. Lean writes an underscore
for something that is not used:
-/

namespace RelevantLogicTest.Tour

open RelevantLogic

example (cheese : Prop) : cheese → 2 + 2 = 4 := fun _ => rfl

/-!
**Relevant logic** looks for an “if … then” for which such a proof is not enough. The best known
system is called R and was developed by Alan Anderson and Nuel Belnap. In the library `ProvableR φ`
says that `φ` is a theorem of R, and `⇒` is its “if … then”.

# A premise has to be used

One can imagine premises as things that lie on a table. For R, their order does not matter, and a
premise may be used several times. But at the end each of them must have been used at least once.
-/

/-- The order of two premises can be exchanged. -/
example {Atom : Type} (φ ψ χ : Formula Atom) :
    ProvableR ((φ ⇒ ψ ⇒ χ) ⇒ (ψ ⇒ φ ⇒ χ)) :=
  .permutation φ ψ χ

/-- A premise that is used twice needs to be there only once. -/
example {Atom : Type} (φ ψ : Formula Atom) : ProvableR ((φ ⇒ φ ⇒ ψ) ⇒ (φ ⇒ ψ)) :=
  .contraction φ ψ

/-- But “if `p`, then `p` also follows from `q`” is not a theorem: `q` is not used. -/
example : ¬ ProvableR (.atom 0 ⇒ .atom 1 ⇒ .atom 0 : Formula (Fin 2)) :=
  ProvableR.not_weakening

/-!
Here are some more laws of the usual logic and what becomes of them. For each “no” the library has a
proof that there is no proof.

| In words | Formula | Theorem of R? |
| --- | --- | --- |
| `p`, or not `p` | `p ⋎ ∼p` | yes |
| What implies its own negation is false | `(p ⇒ ∼p) ⇒ ∼p` | yes |
| Everything implies that `q` implies `q` | `p ⇒ (q ⇒ q)` | no |
| A contradiction implies everything | `p ⋏ ∼p ⇒ q` | no |
| `p` or `q`, but not `p`, so `q` | `(p ⋎ q) ⋏ ∼p ⇒ q` | no |

The last line is a high price, because everybody argues in this way. But together with other laws
of R it would bring back the line above it.

# Both parts must speak about the same thing

What has the cheese to do with the rain? Belnap made this question precise in 1960. If `φ ⇒ ψ` is a
theorem of R, then `φ` and `ψ` have an atom in common, that is, one of the basic sentences from
which they are built.
-/

/-- Two basic sentences: the moon is made of cheese, and it is raining. -/
inductive Claim
  | cheese | rain
  deriving DecidableEq

example {Atom : Type} {φ ψ : Formula Atom} (h : ProvableR (φ ⇒ ψ)) :
    ∃ a, a ∈ φ.atoms ∧ a ∈ ψ.atoms :=
  h.exists_shared_atom

/-- “If the moon is made of cheese, then it is raining or not raining” is not a theorem. -/
example :
    ¬ ProvableR (.atom Claim.cheese ⇒ .atom Claim.rain ⋎ ∼(.atom Claim.rain)) := by
  intro h
  obtain ⟨a, h₁, h₂⟩ := h.exists_shared_atom
  cases a <;> simp [Formula.atoms] at h₁ h₂

/-!
A common atom is necessary, but it is not sufficient. The formula `p ⇒ (p ⇒ p)` has only one atom
and is still no theorem of R. The identity `p ⇒ p` uses one `p`, and the other `p` is left over.
-/

example : ¬ ProvableR (.atom 0 ⇒ .atom 0 ⇒ .atom 0 : Formula (Fin 3)) :=
  ProvableR.not_mingle

/-!
# The proof calculates with eight values

How does one show something about *all* theorems? Belnap used eight values instead of true and
false: `-3, -2, -1, -0, +0, +1, +2, +3`. They are called `m3` to `m0` and `p0` to `p3` in Lean, for
minus and plus. There is a table for each connective, and every theorem of R always gets a value
with a plus.
-/

example {Atom : Type} {φ : Formula Atom} (h : ProvableR φ) (v : Atom → Belnap) :
    (φ.belnap v).designated :=
  h.designated v

/-!
Now suppose that `φ` and `ψ` have no atom in common. Give all atoms of `φ` the value `+1` and all
atoms of `ψ` the value `+2`. Calculating with `+1` and `-1` leads to nothing but `+1` and `-1`, and
the same holds for `+2` and `-2`.
-/

example : ∀ x ∈ [Belnap.m1, .p1], ∀ y ∈ [Belnap.m1, .p1],
    x.neg ∈ [Belnap.m1, .p1] ∧ x.conj y ∈ [Belnap.m1, .p1] ∧
      x.disj y ∈ [Belnap.m1, .p1] ∧ x.imp y ∈ [Belnap.m1, .p1] := by
  decide

/-!
So `φ` has the value `+1` or `-1`, and `ψ` has the value `+2` or `-2`. In all four cases the table
gives `-3` for `φ ⇒ ψ`. This is a minus, so `φ ⇒ ψ` is not a theorem.
-/

example : ∀ x ∈ [Belnap.m1, .p1], ∀ y ∈ [Belnap.m2, .p2], x.imp y = .m3 := by decide

/-!
The library uses a refinement of this argument and proves more: the common atom even occurs with the
same sign on both sides (`ProvableR.exists_shared_signed_atom`).

# A place where a contradiction holds

To refute `p ⋏ ∼p ⇒ q` one needs a situation in which `p` and `∼p` hold and `q` does not. Richard
Routley and Robert Meyer found models in which this is possible. Such a **frame** consists of
points. Each point `a` has a partner `a*`, its star, and “not `p`” holds at `a` if `p` does *not*
hold at `a*`. Two points are enough:

```figure
here (0,0) "here" "p and ∼p hold, q does not" .mark
there (1.8,0) "there" "neither p nor ∼p holds"
here <-> there "star"
caption: Only “here” has `p`. Since `p` is missing “there”, the sentence `∼p` holds “here”.
```

In the library the two points are called `false` (here) and `true` (there).
-/

/-- `p` holds here and not there, and `q` holds nowhere. -/
abbrev onlyHere : paradoxFrame.Valuation (Fin 2) :=
  paradoxValuation true false false false

example : paradoxFrame.Holds onlyHere false (.atom 0 ⋏ ∼(.atom 0)) ∧
    ¬ paradoxFrame.Holds onlyHere false (.atom 1) := by decide

example : ¬ paradoxFrame.Holds onlyHere true (.atom 0) ∧
    ¬ paradoxFrame.Holds onlyHere true (∼(.atom 0)) := by decide

/-!
And “if … then”? A frame has a relation `R a b c` between *three* points. One can read it so: what
`a` says about “if … then”, applied to what holds at `b`, gives something that holds at `c`. So
`φ ⇒ ψ` holds at `a` if for all `b` and `c` with `R a b c`: when `φ` holds at `b`, then `ψ` holds
at `c`.

Each axiom of R now becomes a property of this relation. A frame makes the axiom true exactly if it
has the property. For example, `φ ⇒ ((φ ⇒ ψ) ⇒ ψ)` belongs to “`R a b c` implies `R b a c`”.
-/

example {W : Type} {F : Frame W} :
    F.Valid (.atom 0 ⇒ (.atom 0 ⇒ .atom 1) ⇒ .atom 1 : Formula (Fin 3)) ↔
      ∀ a b c, F.R a b c → F.R b a c :=
  Scheme.valid_iff_condition (s := .assertion)

/-!
All theorems of R hold in the frames with the right properties. So one such frame that refutes a
formula shows that the formula is not a theorem. This is how the library proves each “no”
in the table, and also the one for `p ⇒ (p ⇒ p)`.
-/

/-- Soundness: what is provable in R holds in every frame with the four properties for R. -/
example {W Atom : Type} {φ : Formula Atom} (h : ProvableR φ) {F : Frame W}
    (hF : ∀ s ∈ Scheme.R, s.Condition F) : F.Valid φ :=
  h.valid hF

/-!
One thing cannot be had. Alasdair Urquhart showed in 1984 that no computer program can decide for
every formula whether it is a theorem of R. This is not proved in this library.
-/

end RelevantLogicTest.Tour
