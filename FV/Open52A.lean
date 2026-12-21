import FV.Open52AS
import FV.Open52AT
import FV.Open52AB

/-!
# FV §14–15 (`fvf_Core52`): the Brownian/kernel interface statements of `FV/Open52Defs.lean`

* `fvqa_KDScale` (`FV/Open52AS.lean`): Brownian scaling + time reversal of `fvx_KD`.
* `fvqa_KDShift` (`FV/Open52AT*.lean`): translation continuity of `fvx_KD` (premise
  `Imported.WedgeKernelCK`).
* `fvqa_bridge` (`FV/Open52AB*.lean`): bridge identity via the simple Markov property (proved
  from Mathlib's `IsPreBrownianReal.indepFun_shift`) and the killed heat kernel (premises
  `Imported.WedgeKernelCK`, `Imported.WedgeKernelPolar`).
-/
