import FV.ShieldWalk
import FV.ShieldAtoms
import FV.ShieldGap

/-!
# FV §5: the race and gap estimates for the word (U2: eqs. `rw-race`, `rw-gap`)

Assembly of the abstract clock estimates (`FV/ShieldWalk*.lean`), the exact word ↔ atom-walk
representation (`FV/ShieldAtoms*.lean`) and the unconditioned gap (`FV/ShieldGap.lean`).
Premises: `GMS.Imported.SheffieldCoupling`, `GMS.Imported.LevelCross` (GS II/GMS premises),
`FV.Imported.ReducedWalkTail` (Berestycki–Da Silva), `FV.Imported.HarrisProduct`; and, for the
gap only, `FV.fvd_BrownianGapPos` (FV l.1814-1827, whose proof uses the §4 result
sec:renewal-maximum, l.1437-1470, of another chunk).
-/

open Sheffield MeasureTheory ProbabilityTheory

noncomputable section

namespace FV

/-- **eq. `rw-race`** (l.1533): `P[J_h^H < J_c^C] ≍ min{1, c/h}`. -/
theorem fvd_rw_race (hSC : GMS.Imported.SheffieldCoupling) (hLC : GMS.Imported.LevelCross)
    (hT : Imported.ReducedWalkTail) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) : fvd_RaceBound p := by
  have := fvd_A_stepLaw_prob p hp0 hp
  have hJ := fvd_A_hJ_of hLC (hSC p hp0 hp).some
  obtain ⟨c₁, C₁, hc₁, hC₁, hb⟩ := fvd_W_race p hp0 hp hT
  refine ⟨c₁, C₁, hc₁, hC₁, fun h c hh hc => ?_⟩
  rw [fvd_A_transfer_race p hp0 hp hJ hh hc]
  exact hb h c hh hc

/-- **eq. `rw-gap`** (l.1538): for every `ε > 0` there are `δ > 0`, `h₀` with
`P[O_h < δh, J_h^H < J_c^C] ≤ ε P[J_h^H < J_c^C]` for `h ≥ h₀`, `c ≥ 1`. -/
theorem fvd_rw_gap (hSC : GMS.Imported.SheffieldCoupling) (hLC : GMS.Imported.LevelCross)
    (hT : Imported.ReducedWalkTail) (hH : Imported.HarrisProduct)
    (hGap : fvd_BrownianGapPos) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) : fvd_GapBound p := by
  have := fvd_A_stepLaw_prob p hp0 hp
  have hJ := fvd_A_hJ_of hLC (hSC p hp0 hp).some
  have hUW := fvd_uncondGap hSC hLC hGap hp0 hp
  have hUG : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p)
        {a | (fvd_gapO a m : ℝ) ≤ δ * m}).toReal ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, m₀, hm⟩ := hUW ε hε
    refine ⟨δ, hδ, max m₀ 1, fun m hm' => ?_⟩
    rw [← fvd_A_transfer_uncond p hp0 hp (le_trans (le_max_right _ _) hm') δ]
    exact hm m (le_trans (le_max_left _ _) hm')
  intro ε hε
  obtain ⟨δ, hδ, h₀, hb⟩ := fvd_W_gap p hp0 hp hT hH hUG ε hε
  refine ⟨δ, hδ, max h₀ 1, fun h c hh hc => ?_⟩
  have hh1 : 1 ≤ h := le_trans (le_max_right _ _) hh
  rw [fvd_A_transfer_gap p hp0 hp hJ hh1 hc δ, fvd_A_transfer_race p hp0 hp hJ hh1 hc]
  exact hb h c (le_trans (le_max_left _ _) hh) hc

end FV
