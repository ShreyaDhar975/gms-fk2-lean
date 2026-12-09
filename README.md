# Lean formalizations: Gwynne–Sun FK II and the finite-volume paper

Lean 4 (v4.36) / Mathlib formalizations of

1. **Gwynne–Sun, "Scaling limits for the critical Fortuin–Kasteleyn model on a random planar map II:
   local estimates and empty reduced word exponent"** (arXiv 1505.03375) — library `GMSFK2`.
   Complete: every result is proved; cited (not paper-internal) results are explicit `Imported.*`
   hypotheses, never axioms.
2. **The finite-volume paper** `source/finite_volume_proof_reviewed.tex` — library `FV`.
   Most results are proved; Theorems 1.1 (`FV.fv_thm_finite_path'`) and 1.2 (`FV.fv_thm_finite_cones'`)
   are proved from a few explicitly stated hypotheses corresponding to the parts not yet formalized
   (see PROGRESS_LOG.md, "open" items).

Depends on the GMS I formalization (github.com/ShreyaDhar975/gms-cone-times-lean), which in turn
depends on the Sheffield hamburger–cheeseburger formalization.

Build:

    lake exe cache get   # Mathlib cache
    lake build           # builds GMSFK2 and FV

All main theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (check with
`#print axioms`). `PROGRESS_LOG.md` records, for every result: the Lean name, the premises used,
deviations from the paper (with corrections of false statements and repaired proof gaps), and
what remains open. `source/FV_PLAN.md` is the result-by-result plan for the finite-volume paper.

Written with substantial help from an AI system (Anthropic's Claude). Lean checks every proof;
the faithfulness of the Lean statements to the papers has not yet been checked by an expert.
