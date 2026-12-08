import FV.LargeBlockGood1

/-!
# FV §10: the local loop event and the intrinsic good-edge event

* `FV/LargeBlockGood0.lean`: locality of `fvl_A` (Lemma 39, measurability part, l.4004-4036):
  `fvl_A_local`, `fvl_g_A_local`, and the amplification hypothesis `fvl_g_a_Local`
  (`fvl_a_Local (fvl_a_GA a b)`, used by `FV/LargeBlockAmp.lean`).
* `FV/LargeBlockGood1.lean`: the dictionary between switches at the marked edge and small
  filled hulls (`fvl_g_SH_of_sw`, `fvl_g_sw_of_SH`), nesting of giant components
  (`fvl_g_nest`, `fvl_g_lt_of_ssub`), and `fvl_good_D`: a good edge of a full block is
  intrinsically good (l.4182-4232).
-/
