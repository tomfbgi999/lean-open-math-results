# Verification and provenance

This is a standalone Lean 4 proof addressing Michael Hardy's [MathOverflow question 278606](https://mathoverflow.net/questions/278606/will-a-slightly-differently-shaped-torus-make-this-guess-about-plane-sections-of), also listed on [Left to Solve](https://lefttosolve.com/p/mo-278606). The older thread established that a particular circular-torus construction fails. This proof addresses the subsequent question about changing the profile.

The precise model is stated in the source. In particular, the meridional profile is periodic, regular, of class C², and has strictly positive radius; the target conformal branched map is expressed in ordinary stereographic coordinates. The proof does not assert anything about arbitrary nonsmooth profiles, arbitrary reassignments of target planes, or unverified statements outside this model. Proof.md describes how the proposed Jacobi map fits this model, and how reflection also rules out the antiholomorphic case. The theorem in Lean is for the holomorphic chart model.

The three original Lean source files were extracted from a byte-verified archive and successfully recompiled on a separate computer using the versions recorded in README.md. See logs/independent-verify.log for the replay. The final theorem has only the conventional Lean axioms propext, Classical.choice and Quot.sound. No platform submission or acceptance is claimed. Source links and paraphrases are included for attribution; no third-party question text or Mathlib source is distributed here.

GPT-6.2 Sol High formalized the proof; the Dot supplied the obstruction strategy and independently checked the formal scope and rebuilt the exact Lean files.
