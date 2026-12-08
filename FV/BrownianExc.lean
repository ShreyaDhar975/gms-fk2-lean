import FV.BrownianExcQuad

/-! # FV §2, Lemmas 2–4 at path level: top file

* Lemma `lem:bi-corner-bridge` (Lemma 2), every number of observation times:
  `fvx_exc_mass` (excursion densities are probability densities), `fvx_brj_mass` (bridge
  densities with arbitrary start/end times are probability densities), `fvx_tv_times` (total
  variation convergence as `x, y → 0`, `a → 0`, `b → T`) — `FV/BrownianExcMass.lean`, using the
  chain integration lemma `fvx_chain` (`FV/BrownianExcChain.lean`).
* Proposition `prop:bi-identification` (Lemma 3): all finite-dimensional distributions
  (`fvx_identification`, `fvx_identification_law`, `FV/BrownianExcIdent.lean`); path level
  (`fvx_identification_path`, `fvx_identification_path_eq`, `FV/BrownianExcPathId.lean`);
  uniqueness of the excursion law on `C([0,T], ℝ²)` (`fvx_IsExc_unique`,
  `FV/BrownianExcPath.lean`).
* Lemma `lem:bi-integrated` (Lemma 4): wedge form `fvx_integrated` (`FV/BrownianExcInteg.lean`,
  with weak continuity of the bridge kernel for all `j`, `fvx_Kp_continuousAt`,
  `FV/BrownianExcKernel.lean`); quadrant form with the whitening map, `fvx_integrated_quadrant`
  (`FV/BrownianExcQuad.lean`, `FV/BrownianExcWhite.lean`: `fvx_white_cov`, `fvx_white_image`).

Premise: `FV.Imported.WedgeKernelCK` only (no new premises). Not formalized: the independent
construction of the excursion from the cone meander (paper l.546–561); existence of the
excursion law is obtained only as part of the conclusion of `fvx_integrated(_quadrant)`.
-/
