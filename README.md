# relevant-logic

[![CI](https://github.com/moenarch-research/relevant-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/relevant-logic/actions/workflows/ci.yml)

Relevant logics from the basic system B to the logic R, in Lean 4 on top of Mathlib: Hilbert systems, Routley–Meyer frames and variable sharing.

## Contents

| Module | What it covers |
| --- | --- |
| [`RelevantLogic.Hilbert`](RelevantLogic/Hilbert.lean) | the basic logic B and its extensions by eleven axiom schemes; the logic R of Anderson and Belnap; permutation, prefixing, reductio and excluded middle derived in R; the two descriptions of R agree |
| [`RelevantLogic.Frame`](RelevantLogic/Frame.lean) | Routley–Meyer frames with ternary relation, star and base point; soundness; for each scheme a condition on frames that holds iff the frame validates the scheme; Routley and Meyer’s postulates for R |
| [`RelevantLogic.VariableSharing`](RelevantLogic/VariableSharing.lean) | Belnap’s matrix with eight values; if `φ ⇒ ψ` is a theorem of R then `φ` and `ψ` share an atom, even one with the same sign |
| [`RelevantLogic.Countermodels`](RelevantLogic/Countermodels.lean) | the paradoxes of implication, explosion, disjunctive syllogism and mingle are not theorems of R; no additional scheme is a theorem scheme of B; independence of contraction, contraposition and assertion |

The basic system has the axioms and rules of Priest’s textbook. R is given twice: as an extension of B, and with the axioms of Anderson and Belnap and the two rules modus ponens and adjunction.

For example:

```lean
theorem ProvableR.exists_shared_signed_atom {φ ψ : Formula Atom} (h : ProvableR (φ ⇒ ψ)) :
    ∃ s a, a ∈ φ.signedAtoms s ∧ a ∈ ψ.signedAtoms s
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "RelevantLogic"
git = "https://github.com/moenarch-research/relevant-logic"
rev = "v0.1.0"
```

Then `import RelevantLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The language is propositional, without the constant `t` and without fusion. Soundness for Routley–Meyer frames is proved, and completeness is not. Frames have a single base point; models with a set of normal worlds are not covered.

Belnap’s matrix is used for soundness only. It does not characterise R. No finite matrix can, because R is undecidable (A. Urquhart 1984); that result is not formalised here. Ticket entailment T, RW and RM are defined as sets of schemes, but the library proves only a few facts about them. Entailment E is not defined.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## Origin

Written for moenarch-research.

## References

* A. R. Anderson and N. D. Belnap, *Entailment: The Logic of Relevance and Necessity*, vol. 1 (1975)
* N. D. Belnap, *Entailment and relevance*, The Journal of Symbolic Logic 25 (1960)
* G. Priest, *An Introduction to Non-Classical Logic*, 2nd ed. (2008), ch. 10
* S. Read, *Relevant Logic: A Philosophical Examination of Inference* (1988)
* R. Routley and R. K. Meyer, *The semantics of entailment*, in H. Leblanc (ed.), *Truth, Syntax and Modality* (1973)

## Licence

[Apache 2.0](LICENSE)
