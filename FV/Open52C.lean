import FV.Open52C11

/-!
# FV §15 (`fvf_Core52`): discrete machinery (part C)

* (C-I) structure of the window mark: `fvqc_mark_of_sel`, `fvqc_sel_of_nonempty`,
  `fvqc_sel_props`, `fvqc_sel_unique` (files `Open52C1`, `Open52C2`).
* (C-II) path identity `Zⁿ(t) = w + √λ · σ_h(bp((κ − t)/λ))`: `fvqc_path_identity`
  (`Open52C3`, `Open52C4`).
* (C-III) decomposition of `E_ℚ[Ξ ; Reg]` into admissible cells: `fvqc_decomp`,
  `fvqc_Adm_props` (`Open52C5`–`Open52C8`).
* (C-IV) regularization probability: extended continuous mapping `fvqc_ecm`, `fvqc_ecm_ev`
  (`Open52C9`); few `F` under `ℚₙ`: `fvqc_fewF_Q`, `fvqc_fewF_Q2`, `fvqc_F_emb_le`
  (`Open52C10`); reduction to the deterministic sequential property: `fvqc_reg_prob`
  (`Open52C11`).

Deviation from the paper: the window centre must be off the lattice `1 − ℤ/(2n)`
(`fvqc_offLattice`), otherwise two touching flexible intervals can make `fvt_flexMark` not
come from a single interval.
-/
