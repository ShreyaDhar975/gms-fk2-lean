import FV.Open52EDefs
import FV.Open52A
import FV.Open52B
import FV.Open52C
import FV.Open52D

/-!
# FV §15 (`fvf_Core52`), part E1: the test functional and its transported form

* `fvqe_Xi0`: the integrand of `eq:bi-integrated` as a function of the values
  `(Z(τ), Z(a), Z(c))`: `(F(Z(τ)) - K F(Z(a), Z(c))) g(Z(a), Z(c))`; jointly continuous and bounded
  (`fvqe_Xi0_cont`, `fvqe_Xi0_bound`).
* `fvqe_Phi`: the transported functional of the backwards interior path
  `Φ(θ, f) = Ξ₀(w + √λ' σ_h f(e(τ)), …)` with `λ' = max λ lmin` and evaluation times
  `e(s) = min t ((κ - s)/λ')`; jointly continuous on `fvqc_Θ × PathL`, bounded, and depending only
  on `f` on `(-∞, t]` (`fvqe_Phi_cont`, `fvqe_Phi_bound`, `fvqe_Phi_local`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace FV

open GMS GMS.FK2

variable {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

/-- The open quadrant `D`. -/
abbrev fvqe_D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)

/-- The integrand of `eq:bi-integrated` as a function of the path values. -/
def fvqe_Xi0 {j : ℕ} (τ : Fin (j + 1) → ℝ) (a c : ℝ) (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (u : Fin (j + 1) → ℝ × ℝ) (x y : ℝ × ℝ) : ℝ :=
  (F u - fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F x y) * g (x, y)

lemma fvqe_KD_cont (hCK : Imported.WedgeKernelCK) {j : ℕ} {τ : Fin (j + 1) → ℝ}
    (hτ : StrictMono τ) {a c : ℝ} (ha : a < τ 0) (hc : τ (Fin.last j) < c)
    (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) (xy : (ℝ × ℝ) × (ℝ × ℝ)) (hxy : xy ∈ fvqe_D ×ˢ fvqe_D) :
    ContinuousAt (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
      fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F xy.1 xy.2) xy := by
  obtain ⟨hω1, hω2⟩ := fvx_omega_range p hp0 hp1
  have hF' : Measurable (fun z : Fin (j + 1) → ℝ × ℝ => F fun i => (fvx_whiteH p hp0 hp1).symm (z i)) :=
    F.continuous.measurable.comp (Measurable.of_eval fun i =>
      (fvx_whiteH p hp0 hp1).symm.continuous.measurable.comp (measurable_pi_apply i))
  have hW : ((fvx_whiteH p hp0 hp1) xy.1, (fvx_whiteH p hp0 hp1) xy.2) ∈ fvx_Wc (fvx_omega p) ×ˢ fvx_Wc (fvx_omega p) :=
    ⟨(fvx_whiteH_quadrant p hp0 hp1 _).1 hxy.1, (fvx_whiteH_quadrant p hp0 hp1 _).1 hxy.2⟩
  have hC : ∀ z, |(fun z : Fin (j + 1) → ℝ × ℝ => F fun i => (fvx_whiteH p hp0 hp1).symm (z i)) z| ≤ ‖F‖ :=
    fun z => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _
  have hK := fvx_Kc_continuousAt hCK (fvx_omega p) hω1 hω2 τ hτ a c ha hc hF' hC _ hW
  have hin : Continuous (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => ((fvx_whiteH p hp0 hp1) xy.1, (fvx_whiteH p hp0 hp1) xy.2)) :=
    ((fvx_whiteH p hp0 hp1).continuous.comp continuous_fst).prodMk ((fvx_whiteH p hp0 hp1).continuous.comp continuous_snd)
  exact ContinuousAt.comp (f := fun xy : (ℝ × ℝ) × (ℝ × ℝ) => ((fvx_whiteH p hp0 hp1) xy.1, (fvx_whiteH p hp0 hp1) xy.2)) hK hin.continuousAt

lemma fvqe_KD_bound (hCK : Imported.WedgeKernelCK) {j : ℕ} {τ : Fin (j + 1) → ℝ}
    (hτ : StrictMono τ) {a c : ℝ} (ha : a < τ 0) (hc : τ (Fin.last j) < c)
    (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) {x y : ℝ × ℝ} (hx : x ∈ fvqe_D) (hy : y ∈ fvqe_D) :
    |fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F x y| ≤ ‖F‖ := by
  obtain ⟨hω1, hω2⟩ := fvx_omega_range p hp0 hp1
  exact fvx_Kc_bound hCK (fvx_omega p) hω1 hω2 τ hτ a c ha hc
    (fun z => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _) _ _
    ((fvx_whiteH_quadrant p hp0 hp1 _).1 hx) ((fvx_whiteH_quadrant p hp0 hp1 _).1 hy)

lemma fvqe_KDg_cont (hCK : Imported.WedgeKernelCK) {j : ℕ} {τ : Fin (j + 1) → ℝ}
    (hτ : StrictMono τ) {a c : ℝ} (ha : a < τ 0) (hc : τ (Fin.last j) < c)
    (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hg : Continuous g)
    (hgs : tsupport g ⊆ fvqe_D ×ˢ fvqe_D) :
    Continuous (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
      fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F xy.1 xy.2 * g xy) := by
  refine continuous_iff_continuousAt.2 fun xy => ?_
  by_cases h : xy ∈ fvqe_D ×ˢ fvqe_D
  · exact (fvqe_KD_cont hp0 hp1 hCK hτ ha hc F xy h).mul hg.continuousAt
  · have hx : xy ∉ tsupport g := fun hx => h (hgs hx)
    have hz : ∀ᶠ q in 𝓝 xy, fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F q.1 q.2 *
        g q = 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hx) fun q hq => by
        rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]
    refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [hz] with q hq using hq.symm

lemma fvqe_KDg_bound (hCK : Imported.WedgeKernelCK) {j : ℕ} {τ : Fin (j + 1) → ℝ}
    (hτ : StrictMono τ) {a c : ℝ} (ha : a < τ 0) (hc : τ (Fin.last j) < c)
    (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} {Cg : ℝ}
    (hCg : ∀ xy, |g xy| ≤ Cg) (hgs : tsupport g ⊆ fvqe_D ×ˢ fvqe_D) (x y : ℝ × ℝ) :
    |fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F x y * g (x, y)| ≤ ‖F‖ * Cg := by
  by_cases h : (x, y) ∈ tsupport g
  · rw [abs_mul]
    exact mul_le_mul (fvqe_KD_bound hp0 hp1 hCK hτ ha hc F (hgs h).1 (hgs h).2) (hCg _)
      (abs_nonneg _) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero, abs_zero]
    exact mul_nonneg (norm_nonneg _) ((abs_nonneg _).trans (hCg (x, y)))

lemma fvqe_Xi0_cont (hCK : Imported.WedgeKernelCK) {j : ℕ} {τ : Fin (j + 1) → ℝ}
    (hτ : StrictMono τ) {a c : ℝ} (ha : a < τ 0) (hc : τ (Fin.last j) < c)
    (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hg : Continuous g)
    (hgs : tsupport g ⊆ fvqe_D ×ˢ fvqe_D) :
    Continuous (fun q : (Fin (j + 1) → ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      fvqe_Xi0 hp0 hp1 τ a c F g q.1 q.2.1 q.2.2) := by
  have h1 := fvqe_KDg_cont hp0 hp1 hCK hτ ha hc F hg hgs
  have e : (fun q : (Fin (j + 1) → ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      fvqe_Xi0 hp0 hp1 τ a c F g q.1 q.2.1 q.2.2) = fun q =>
      F q.1 * g q.2 - fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F q.2.1 q.2.2 * g q.2 := by
    funext q; simp only [fvqe_Xi0]; ring
  rw [e]
  exact ((F.continuous.comp continuous_fst).mul (hg.comp continuous_snd)).sub
    (h1.comp continuous_snd)

lemma fvqe_Xi0_bound (hCK : Imported.WedgeKernelCK) {j : ℕ} {τ : Fin (j + 1) → ℝ}
    (hτ : StrictMono τ) {a c : ℝ} (ha : a < τ 0) (hc : τ (Fin.last j) < c)
    (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} {Cg : ℝ}
    (hCg : ∀ xy, |g xy| ≤ Cg) (hgs : tsupport g ⊆ fvqe_D ×ˢ fvqe_D) (u : Fin (j + 1) → ℝ × ℝ)
    (x y : ℝ × ℝ) : |fvqe_Xi0 hp0 hp1 τ a c F g u x y| ≤ 2 * ‖F‖ * Cg := by
  have e : fvqe_Xi0 hp0 hp1 τ a c F g u x y =
      F u * g (x, y) - fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F x y * g (x, y) := by
    simp only [fvqe_Xi0]; ring
  rw [e]
  have h1 : |F u * g (x, y)| ≤ ‖F‖ * Cg := by
    rw [abs_mul, ← Real.norm_eq_abs (F u)]
    exact mul_le_mul (F.norm_coe_le_norm _) (hCg _) (abs_nonneg _) (norm_nonneg _)
  have h2 := fvqe_KDg_bound hp0 hp1 hCK hτ ha hc F hCg hgs x y
  have := abs_sub (F u * g (x, y))
    (fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F x y * g (x, y))
  linarith

/-! ## The transported functional -/

/-- `λ' = max λ lmin`. -/
def fvqe_lam (lmin : ℝ) (θ : fvqc_Θ) : ℝ := max θ.2.1 lmin

/-- Evaluation time `min t ((κ - s)/λ')` of physical time `s`. -/
def fvqe_time (t lmin : ℝ) (θ : fvqc_Θ) (s : ℝ) : ℝ := min t ((θ.2.2.1 - s) / fvqe_lam lmin θ)

/-- The physical point `w + √λ' σ_h f(e(s))`. -/
def fvqe_pt (t lmin : ℝ) (θ : fvqc_Θ) (f : PathL) (s : ℝ) : ℝ × ℝ :=
  θ.1 + Real.sqrt (fvqe_lam lmin θ) • fvqc_sig θ.2.2.2 (f (fvqe_time t lmin θ s))

/-- **The transported test functional** `Φ(θ, f)`. -/
def fvqe_Phi {j : ℕ} (τ : Fin (j + 1) → ℝ) (a c : ℝ) (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (t lmin : ℝ) (θ : fvqc_Θ) (f : PathL) : ℝ :=
  fvqe_Xi0 hp0 hp1 τ a c F g (fun i => fvqe_pt t lmin θ f (τ i)) (fvqe_pt t lmin θ f a)
    (fvqe_pt t lmin θ f c)

lemma fvqe_sig_cont : Continuous (fun q : Bool × (ℝ × ℝ) => fvqc_sig q.1 q.2) := by
  refine continuous_prod_of_discrete_left.2 fun h => ?_
  cases h
  · exact continuous_swap
  · exact continuous_id

lemma fvqe_lam_pos {lmin : ℝ} (hl : 0 < lmin) (θ : fvqc_Θ) : 0 < fvqe_lam lmin θ :=
  hl.trans_le (le_max_right _ _)

lemma fvqe_pt_cont {t lmin : ℝ} (hl : 0 < lmin) (s : ℝ) :
    Continuous (fun q : fvqc_Θ × PathL => fvqe_pt t lmin q.1 q.2 s) := by
  have hlam : Continuous (fun q : fvqc_Θ × PathL => fvqe_lam lmin q.1) :=
    (continuous_fst.comp (continuous_snd.comp continuous_fst)).max continuous_const
  have htime : Continuous (fun q : fvqc_Θ × PathL => fvqe_time t lmin q.1 s) :=
    continuous_const.min (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      continuous_fst))).sub continuous_const).div hlam fun q => (fvqe_lam_pos hl _).ne')
  have hev : Continuous (fun q : fvqc_Θ × PathL => q.2 (fvqe_time t lmin q.1 s)) :=
    continuous_eval.comp (continuous_snd.prodMk htime)
  have hsig : Continuous (fun q : fvqc_Θ × PathL =>
      fvqc_sig q.1.2.2.2 (q.2 (fvqe_time t lmin q.1 s))) :=
    fvqe_sig_cont.comp ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      continuous_fst))).prodMk hev)
  exact (continuous_fst.comp continuous_fst).add ((Real.continuous_sqrt.comp hlam).smul hsig)

lemma fvqe_Phi_cont (hCK : Imported.WedgeKernelCK) {j : ℕ} {τ : Fin (j + 1) → ℝ}
    (hτ : StrictMono τ) {a c : ℝ} (ha : a < τ 0) (hc : τ (Fin.last j) < c)
    (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hg : Continuous g)
    (hgs : tsupport g ⊆ fvqe_D ×ˢ fvqe_D) {t lmin : ℝ} (hl : 0 < lmin) :
    Continuous (fun q : fvqc_Θ × PathL => fvqe_Phi hp0 hp1 τ a c F g t lmin q.1 q.2) := by
  have hX := fvqe_Xi0_cont hp0 hp1 hCK hτ ha hc F hg hgs
  have hin : Continuous (fun q : fvqc_Θ × PathL =>
      ((fun i => fvqe_pt t lmin q.1 q.2 (τ i)), fvqe_pt t lmin q.1 q.2 a,
        fvqe_pt t lmin q.1 q.2 c)) :=
    (continuous_pi fun i => fvqe_pt_cont hl (τ i)).prodMk
      ((fvqe_pt_cont hl a).prodMk (fvqe_pt_cont hl c))
  refine (hX.comp hin).congr fun q => ?_
  simp only [Function.comp_apply, fvqe_Phi]

lemma fvqe_Phi_bound (hCK : Imported.WedgeKernelCK) {j : ℕ} {τ : Fin (j + 1) → ℝ}
    (hτ : StrictMono τ) {a c : ℝ} (ha : a < τ 0) (hc : τ (Fin.last j) < c)
    (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} {Cg : ℝ}
    (hCg : ∀ xy, |g xy| ≤ Cg) (hgs : tsupport g ⊆ fvqe_D ×ˢ fvqe_D) (t lmin : ℝ) (θ : fvqc_Θ)
    (f : PathL) : |fvqe_Phi hp0 hp1 τ a c F g t lmin θ f| ≤ 2 * ‖F‖ * Cg := by
  unfold fvqe_Phi
  exact fvqe_Xi0_bound hp0 hp1 hCK hτ ha hc F hCg hgs _ _ _

lemma fvqe_Phi_local {j : ℕ} (τ : Fin (j + 1) → ℝ) (a c : ℝ) (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (t lmin : ℝ) (θ : fvqc_Θ) (f f' : PathL)
    (h : ∀ r ≤ t, f r = f' r) :
    fvqe_Phi hp0 hp1 τ a c F g t lmin θ f = fvqe_Phi hp0 hp1 τ a c F g t lmin θ f' := by
  have e : ∀ s, fvqe_pt t lmin θ f s = fvqe_pt t lmin θ f' s := fun s => by
    unfold fvqe_pt
    rw [h (fvqe_time t lmin θ s) (min_le_left _ _)]
  simp only [fvqe_Phi, e]

/-- On parameters satisfying the time conditions, the evaluation time of `s ∈ [a, c]` is
`(κ - s)/λ ∈ (1 - t, t)`. -/
lemma fvqe_time_eq {t lmin a c : ℝ} {θ : fvqc_Θ} (hl : 0 < lmin) (hlam : lmin ≤ θ.2.1)
    (h1 : 1 - t < (θ.2.2.1 - c) / θ.2.1) (h2 : (θ.2.2.1 - a) / θ.2.1 < t) {s : ℝ}
    (hs1 : a ≤ s) (hs2 : s ≤ c) :
    fvqe_time t lmin θ s = (θ.2.2.1 - s) / θ.2.1 ∧ 1 - t < (θ.2.2.1 - s) / θ.2.1 ∧
      (θ.2.2.1 - s) / θ.2.1 < t := by
  have hlp : 0 < θ.2.1 := hl.trans_le hlam
  have hle1 : (θ.2.2.1 - c) / θ.2.1 ≤ (θ.2.2.1 - s) / θ.2.1 :=
    div_le_div_of_nonneg_right (by linarith) hlp.le
  have hle2 : (θ.2.2.1 - s) / θ.2.1 ≤ (θ.2.2.1 - a) / θ.2.1 :=
    div_le_div_of_nonneg_right (by linarith) hlp.le
  refine ⟨?_, by linarith, by linarith⟩
  simp only [fvqe_time, fvqe_lam, max_eq_left hlam]
  exact min_eq_right (by linarith)

end FV
