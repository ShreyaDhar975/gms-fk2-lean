import FV.Open52E2

/-!
# FV §15 (`fvf_Core52`), part E3: the limiting bridge estimate `|Λ(Φ_θ)| ≤ ε' C_g Λ(1)`

**`fvqe_lam_bound`.** For a parameter `θ = (w, λ, κ, h)` satisfying the time conditions
(`[(κ-c)/λ, (κ-a)/λ] ⊂ (1-t, t)`), if the killed bridge kernel in `D` and the one translated by
`w' = w + √λ σ_h(2√α, 0)` differ by at most `ε'` on `tsupport g`, then
`|Λ(z, y; Φ_θ)| ≤ ε' · sup|g| · Λ(z, y; 1)`.

Proof: with `Y = σ_h X` (again a Brownian motion started at `σ_h z`), the weight factorizes as
`1{[1-t, s₁]} · 1{s₀' + D on [s₁, s₂]} · wt_{s₂}` (`fvqe_wt_split`), so the bridge identity
`fvqa_bridge` (Markov property at `s₁`, `s₂`) kills the part with the kernel in `s₀' + D`; by
Brownian scaling/time reversal (`fvqa_KDScale`, `fvqe_KS_scale`) that kernel is the physical
kernel in `w' + D`, which differs from the kernel in `D` by at most `ε'` on `tsupport g`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace FV

open GMS GMS.FK2

variable {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

lemma fvqe_win_eq {r₀ r : ℝ} (f : PathL) (h0 : r₀ ≤ r) (h1 : r ≤ 1) : fvq_win r₀ f r = f r := by
  show f (max r₀ (min r 1)) = f r
  rw [min_eq_left h1, max_eq_right h0]

/-- The transported functional on the window path, in terms of the path values. -/
lemma fvqe_Phi_win {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) {a c : ℝ} (ha : a < τ 0)
    (hc : τ (Fin.last j) < c) (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    {t lmin : ℝ} (ht : t < 1) (hl : 0 < lmin) {θ : fvqc_Θ} (hlam : lmin ≤ θ.2.1)
    (h1 : 1 - t < (θ.2.2.1 - c) / θ.2.1) (h2 : (θ.2.2.1 - a) / θ.2.1 < t) (f : PathL) :
    fvqe_Phi hp0 hp1 τ a c F g t lmin θ (fvq_win (1 - t) f) =
      fvqe_Xi0 hp0 hp1 τ a c F g
        (fun i => θ.1 + Real.sqrt θ.2.1 • fvqc_sig θ.2.2.2 (f ((θ.2.2.1 - τ i) / θ.2.1)))
        (θ.1 + Real.sqrt θ.2.1 • fvqc_sig θ.2.2.2 (f ((θ.2.2.1 - a) / θ.2.1)))
        (θ.1 + Real.sqrt θ.2.1 • fvqc_sig θ.2.2.2 (f ((θ.2.2.1 - c) / θ.2.1))) := by
  have hac : a < c := ha.trans_le ((hτ.monotone (Fin.zero_le _)).trans_lt hc).le
  have key : ∀ s, a ≤ s → s ≤ c → fvqe_pt t lmin θ (fvq_win (1 - t) f) s =
      θ.1 + Real.sqrt θ.2.1 • fvqc_sig θ.2.2.2 (f ((θ.2.2.1 - s) / θ.2.1)) := by
    intro s hs1 hs2
    obtain ⟨e, e1, e2⟩ := fvqe_time_eq hl hlam h1 h2 hs1 hs2
    unfold fvqe_pt
    rw [e, fvqe_win_eq f e1.le (by linarith), fvqe_lam, max_eq_left hlam]
  unfold fvqe_Phi
  rw [key a le_rfl hac.le, key c hac.le le_rfl]
  congr 1
  funext i
  exact key (τ i) (ha.trans_le (hτ.monotone (Fin.zero_le _))).le
    ((hτ.monotone (Fin.le_last _)).trans hc.le)

/-- **Scaling form of the translated-quadrant kernel** (from `fvqa_KDScale`). -/
lemma fvqe_KS_scale {j : ℕ} {τ : Fin (j + 1) → ℝ} (hτ : StrictMono τ) {a c : ℝ} (ha : a < τ 0)
    (hc : τ (Fin.last j) < c) (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) (w : ℝ × ℝ) {lam : ℝ}
    (hlam : 0 < lam) (κ : ℝ) (s₀ y₁ y₂ : ℝ × ℝ) (hy₁ : y₁ - s₀ ∈ fvqe_D) (hy₂ : y₂ - s₀ ∈ fvqe_D) :
    fvq_KS p hp0 hp1 s₀ (fun i => (κ - τ (Fin.rev i)) / lam) ((κ - c) / lam) ((κ - a) / lam)
        (fun u => F fun i => w + Real.sqrt lam • u (Fin.rev i)) y₁ y₂ =
      fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c
        (fun u => F fun i => (w + Real.sqrt lam • s₀) + u i)
        ((w + Real.sqrt lam • y₂) - (w + Real.sqrt lam • s₀))
        ((w + Real.sqrt lam • y₁) - (w + Real.sqrt lam • s₀)) := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have ex : ∀ y : ℝ × ℝ, (w + Real.sqrt lam • y) - (w + Real.sqrt lam • s₀) =
      Real.sqrt lam • (y - s₀) := fun y => by rw [smul_sub]; abel
  have hFtm : Measurable (fun u : Fin (j + 1) → ℝ × ℝ => F fun i => (w + Real.sqrt lam • s₀) + u i) :=
    (F.continuous.comp (continuous_pi fun i => continuous_const.add (continuous_apply i))).measurable
  have hFtb : ∃ C, ∀ u : Fin (j + 1) → ℝ × ℝ,
      |(fun u : Fin (j + 1) → ℝ × ℝ => F fun i => (w + Real.sqrt lam • s₀) + u i) u| ≤ C :=
    ⟨‖F‖, fun u => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _⟩
  rw [ex, ex]
  rw [fvqa_KDScale p hp0 hp1 j τ a c κ lam hlam hτ ha hc _ hFtm hFtb _ _
    (by simp only [Prod.smul_fst, smul_eq_mul]; exact mul_pos hs hy₂.1)
    (by simp only [Prod.smul_snd, smul_eq_mul]; exact mul_pos hs hy₂.2)
    (by simp only [Prod.smul_fst, smul_eq_mul]; exact mul_pos hs hy₁.1)
    (by simp only [Prod.smul_snd, smul_eq_mul]; exact mul_pos hs hy₁.2)]
  rw [inv_smul_smul₀ hs.ne', inv_smul_smul₀ hs.ne']
  unfold fvq_KS
  congr 1
  funext u
  show (F fun i => w + Real.sqrt lam • (s₀ + u (Fin.rev i))) = _
  congr 1
  funext i
  rw [smul_add, add_assoc]

set_option maxHeartbeats 1000000 in
/-- **The limiting bridge estimate.** -/
theorem fvqe_lam_bound (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → PathL} (hZ : IsCorrBM P' p Z)
    {G : ℝ → ℝ × ℝ → ℝ} {CG : ℝ} (hG0 : ∀ a z, 0 ≤ G a z) (hGle : ∀ a z, G a z ≤ CG)
    {t R b α y : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1) (hα : 0 < α) (hb : 0 < b) (hy2 : y ≤ b⁻¹)
    (hreg : fvf_w_Reg G (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4)
      (2 * ((Real.sqrt α)⁻¹) ^ 2) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹))
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0)
    {j : ℕ} {τ : Fin (j + 1) → ℝ} (hτ : StrictMono τ) {a c : ℝ} (ha : a < τ 0)
    (hc : τ (Fin.last j) < c) (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ) {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hg : Continuous g) (hgs : tsupport g ⊆ fvqe_D ×ˢ fvqe_D) {Cg : ℝ} (hCg : ∀ xy, |g xy| ≤ Cg)
    {lmin : ℝ} (hl : 0 < lmin) {θ : fvqc_Θ} (hlam : lmin ≤ θ.2.1)
    (h1 : 1 - t < (θ.2.2.1 - c) / θ.2.1) (h2 : (θ.2.2.1 - a) / θ.2.1 < t) {ε' : ℝ} (hε' : 0 ≤ ε')
    (hη : ∀ xy ∈ tsupport g,
      |fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c
          (fun u => F fun i => (θ.1 + Real.sqrt θ.2.1 • fvqc_sig θ.2.2.2 (2 * Real.sqrt α, 0)) + u i)
          (xy.1 - (θ.1 + Real.sqrt θ.2.1 • fvqc_sig θ.2.2.2 (2 * Real.sqrt α, 0)))
          (xy.2 - (θ.1 + Real.sqrt θ.2.1 • fvqc_sig θ.2.2.2 (2 * Real.sqrt α, 0))) -
        fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F xy.1 xy.2| ≤ ε')
    (z : ℝ × ℝ) :
    |fvq_Lam P' Z G t R b α z y
        (fun f => fvqe_Phi hp0 hp1 τ a c F g t lmin θ (fvq_win (1 - t) f))| ≤
      ε' * Cg * fvq_Lam P' Z G t R b α z y (fun _ => 1) := by
  obtain ⟨w, lam, κ, h⟩ := θ
  simp only at hlam h1 h2 hη ⊢
  have hlam0 : 0 < lam := hl.trans_le hlam
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam0
  have hac : a < c := ha.trans_le ((hτ.monotone (Fin.zero_le _)).trans_lt hc).le
  set r₀ := 1 - t with hr₀
  set s₁ := (κ - c) / lam with hs₁
  set s₂ := (κ - a) / lam with hs₂
  have h12 : s₁ ≤ s₂ := div_le_div_of_nonneg_right (by linarith) hlam0.le
  set s₀ : ℝ × ℝ := (2 * Real.sqrt α, 0) with hs₀
  set s₀' := fvqc_sig h s₀ with hs₀'
  set w' := w + Real.sqrt lam • s₀' with hw'
  set ρ : Fin (j + 1) → ℝ := fun i => (κ - τ (Fin.rev i)) / lam with hρ
  set F' : (Fin (j + 1) → ℝ × ℝ) → ℝ := fun u => F fun i => w + Real.sqrt lam • u (Fin.rev i)
    with hF'
  set hh : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q => g (w + Real.sqrt lam • q.2, w + Real.sqrt lam • q.1)
    with hhh
  set Ψ₁ : PathL → ℝ := fun f => (fvq_stayS s₀ r₀ s₁).indicator 1 (fvqe_psig h f) with hΨ₁
  set Ψ₂ : PathL → ℝ := fun f => fvq_wt G t R b α s₂ y (fvqe_psig h f) with hΨ₂
  set wt := fvq_wt G t R b α r₀ y with hwt
  set A := fvqa_A hp0 hp1 s₀' ρ s₁ s₂ F' hh with hA
  set Bf : PathL → ℝ := fun f => Ψ₁ (fvqe_psig h f) * A (fvqe_psig h f) * Ψ₂ (fvqe_psig h f)
    with hBf
  set Lf : PathL → ℝ := fun f =>
    fvqe_Phi hp0 hp1 τ a c F g t lmin (w, lam, κ, h) (fvq_win (1 - t) f) * wt f with hLf
  -- basic properties of the pieces
  have hρm : StrictMono ρ := fun i i' hii' => by
    simp only [hρ]
    exact div_lt_div_of_pos_right (by linarith [hτ (Fin.rev_lt_rev.2 hii')]) hlam0
  have hρ0 : s₁ < ρ 0 := by
    simp only [hρ, hs₁, Fin.rev_zero]
    exact div_lt_div_of_pos_right (by linarith) hlam0
  have hρl : ρ (Fin.last j) < s₂ := by
    simp only [hρ, hs₂, Fin.rev_last]
    exact div_lt_div_of_pos_right (by linarith) hlam0
  have hF'm : Measurable F' := (F.continuous.comp (by fun_prop : Continuous
    fun u : Fin (j + 1) → ℝ × ℝ => fun i => w + Real.sqrt lam • u (Fin.rev i))).measurable
  have hF'b : ∀ u, |F' u| ≤ ‖F‖ := fun u => by
    rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _
  have hhm : Measurable hh := (hg.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
    (w + Real.sqrt lam • q.2, w + Real.sqrt lam • q.1))).measurable
  have hhb : ∀ q, |hh q| ≤ Cg := fun q => hCg _
  have hwtm : Measurable wt := fvqe_meas_wt r₀ hα hb ht1 hy2 hreg hvan
  have hwt2m : Measurable (fvq_wt G t R b α s₂ y) := fvqe_meas_wt s₂ hα hb ht1 hy2 hreg hvan
  have hwt0 := fvqe_wt_nonneg hG0 t R b hα
  have hwtle := fvqe_wt_le hG0 hGle t R b hα
  have hΨ₁m : Measurable Ψ₁ :=
    (measurable_one.indicator (fvqe_meas_stayS s₀ r₀ s₁)).comp (fvqe_meas_psig h)
  have hΨ₂m : Measurable Ψ₂ := hwt2m.comp (fvqe_meas_psig h)
  have hΨ₁b : ∀ f, |Ψ₁ f| ≤ 1 := fun f => by
    simp only [hΨ₁, indicator]; split_ifs <;> norm_num
  have hΨ₂b : ∀ f, |Ψ₂ f| ≤ α ^ (-(3 / 2 : ℝ)) * CG := fun f => by
    rw [abs_of_nonneg (hwt0 _ _ _)]; exact hwtle _ _ _
  have hloc₁ : ∀ f f' : PathL, (∀ r ≤ s₁, f r = f' r) → Ψ₁ f = Ψ₁ f' := by
    intro f f' hff
    have : fvqe_psig h f ∈ fvq_stayS s₀ r₀ s₁ ↔ fvqe_psig h f' ∈ fvq_stayS s₀ r₀ s₁ := by
      simp only [fvq_stayS, mem_setOf_eq, fvqe_psig_apply]
      exact forall₂_congr fun r hr => by rw [hff r hr.2]
    simp only [hΨ₁, indicator]
    by_cases hf : fvqe_psig h f ∈ fvq_stayS s₀ r₀ s₁
    · rw [if_pos hf, if_pos (this.1 hf)]; rfl
    · rw [if_neg hf, if_neg (fun h' => hf (this.2 h'))]
  have hloc₂ : ∀ f f' : PathL, (∀ r, s₂ ≤ r → f r = f' r) → Ψ₂ f = Ψ₂ f' := by
    intro f f' hff
    exact fvqe_wt_local G y (by linarith) fun r hr => by simp [hff r hr]
  -- the factorization of the weight in the `Y = σ_h X` coordinates
  have hW : ∀ f : PathL, Ψ₁ (fvqe_psig h f) *
      (fvq_stayS s₀' s₁ s₂).indicator 1 (fvqe_psig h f) * Ψ₂ (fvqe_psig h f) = wt f := by
    intro f
    show _ = fvq_wt G t R b α r₀ y f
    rw [fvqe_wt_split G y (by linarith : r₀ ≤ s₁) h12 (by linarith : s₂ ≤ t) f]
    simp only [hΨ₁, hΨ₂, fvqe_psig_psig]
    congr 2
    have hiff := fvqe_stayS_psig h s₀ s₁ s₂ f
    simp only [indicator]
    by_cases hf : f ∈ fvq_stayS s₀ s₁ s₂
    · rw [if_pos (hiff.2 hf), if_pos hf]; rfl
    · rw [if_neg (fun h' => hf (hiff.1 h')), if_neg hf]
  -- pointwise form of `L`
  have hL : ∀ f : PathL, Lf f = wt f *
      (F' (fun i => fvqe_psig h f (ρ i)) -
        fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F
          (w + Real.sqrt lam • fvqe_psig h f s₂) (w + Real.sqrt lam • fvqe_psig h f s₁)) *
      hh (fvqe_psig h f s₁, fvqe_psig h f s₂) := by
    intro f
    simp only [hLf]
    rw [fvqe_Phi_win hp0 hp1 τ hτ ha hc F g ht2 hl (θ := (w, lam, κ, h)) hlam h1 h2 f]
    simp only [fvqe_Xi0, hF', hhh, hρ, fvqe_psig_apply, Fin.rev_rev]
    ring
  have hB : ∀ f : PathL, Bf f = wt f *
      (F' (fun i => fvqe_psig h f (ρ i)) -
        fvq_KS p hp0 hp1 s₀' ρ s₁ s₂ F' (fvqe_psig h f s₁) (fvqe_psig h f s₂)) *
      hh (fvqe_psig h f s₁, fvqe_psig h f s₂) := by
    intro f
    rw [← hW f]
    simp only [hBf, hA, fvqa_A]
    ring
  -- the pointwise error bound
  have hD : ∀ f : PathL, |Lf f - Bf f| ≤ ε' * Cg * wt f := by
    intro f
    rw [hL, hB]
    set Y := fvqe_psig h f
    set Za := w + Real.sqrt lam • Y s₂
    set Zc := w + Real.sqrt lam • Y s₁
    have e : wt f * (F' (fun i => Y (ρ i)) - fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F
          Za Zc) * hh (Y s₁, Y s₂) -
        wt f * (F' (fun i => Y (ρ i)) - fvq_KS p hp0 hp1 s₀' ρ s₁ s₂ F' (Y s₁) (Y s₂)) *
          hh (Y s₁, Y s₂) =
        wt f * ((fvq_KS p hp0 hp1 s₀' ρ s₁ s₂ F' (Y s₁) (Y s₂) -
          fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F Za Zc) * g (Za, Zc)) := by
      simp only [hhh]; ring
    rw [e, abs_mul, abs_of_nonneg (hwt0 _ _ _)]
    have hCg0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg (0, 0))
    by_cases hstay : Y ∈ fvq_stayS s₀' s₁ s₂
    · have hy₁ : Y s₁ - s₀' ∈ fvqe_D := by
        obtain ⟨u1, u2⟩ := hstay s₁ ⟨le_rfl, h12⟩
        exact ⟨by rw [mem_Ioi, Prod.fst_sub]; linarith, by rw [mem_Ioi, Prod.snd_sub]; linarith⟩
      have hy₂ : Y s₂ - s₀' ∈ fvqe_D := by
        obtain ⟨u1, u2⟩ := hstay s₂ ⟨h12, le_rfl⟩
        exact ⟨by rw [mem_Ioi, Prod.fst_sub]; linarith, by rw [mem_Ioi, Prod.snd_sub]; linarith⟩
      have hKS := fvqe_KS_scale hp0 hp1 hτ ha hc F w hlam0 κ s₀' (Y s₁) (Y s₂) hy₁ hy₂
      rw [show fvq_KS p hp0 hp1 s₀' ρ s₁ s₂ F' (Y s₁) (Y s₂) = _ from hKS]
      by_cases hsupp : (Za, Zc) ∈ tsupport g
      · have := hη (Za, Zc) hsupp
        rw [abs_mul]
        calc wt f * (|_| * |g (Za, Zc)|) ≤ wt f * (ε' * Cg) :=
              mul_le_mul_of_nonneg_left (mul_le_mul this (hCg _) (abs_nonneg _)
                ((abs_nonneg _).trans this)) (hwt0 _ _ _)
          _ = ε' * Cg * wt f := by ring
      · rw [image_eq_zero_of_notMem_tsupport hsupp, mul_zero, abs_zero, mul_zero]
        exact mul_nonneg (mul_nonneg hε' hCg0) (hwt0 _ _ _)
    · have h0 : wt f = 0 := by
        have := hW f
        rw [indicator_of_notMem (show fvqe_psig h f ∉ fvq_stayS s₀' s₁ s₂ from hstay), mul_zero,
          zero_mul] at this
        exact this.symm
      rw [show fvq_wt G t R b α r₀ y f = 0 from h0, zero_mul]
      exact mul_nonneg (mul_nonneg hε' hCg0) (hwt0 _ _ _)
  -- integration
  obtain ⟨X, hX⟩ : ∃ X : Ω' → PathL, X = fun ω => fvq_X z r₀ (Z ω) := ⟨_, rfl⟩
  have hXm : Measurable X := hX ▸ (fvqd_meas_X z r₀).comp hZ.1
  have hPhic : Continuous (fun f => fvqe_Phi hp0 hp1 τ a c F g t lmin (w, lam, κ, h) f) := by
    have h0 := fvqe_Phi_cont hp0 hp1 hCK hτ ha hc F hg hgs (t := t) hl
    exact h0.comp₂ continuous_const continuous_id
  have hLm : Measurable Lf :=
    (hPhic.measurable.comp (fvqb_meas_win (1 - t))).mul hwtm
  have hBm : Measurable Bf :=
    ((hΨ₁m.comp (fvqe_meas_psig h)).mul ((fvqa_A_measurable hp0 hp1 s₀' ρ s₁ s₂ hF'm hhm).comp
      (fvqe_meas_psig h))).mul (hΨ₂m.comp (fvqe_meas_psig h))
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = α ^ (-(3 / 2 : ℝ)) * CG := ⟨_, rfl⟩
  rw [← hCw] at hΨ₂b hwtle
  have hLb : ∀ f, ‖Lf f‖ ≤ 2 * ‖F‖ * Cg * Cw := fun f => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwt0 _ _ _)]
    exact mul_le_mul (fvqe_Phi_bound hp0 hp1 hCK hτ ha hc F hCg hgs t lmin _ _) (hwtle _ _ _)
      (hwt0 _ _ _) ((abs_nonneg _).trans (fvqe_Phi_bound hp0 hp1 hCK hτ ha hc F hCg hgs t lmin
        (w, lam, κ, h) 0))
  have hAb := fvqa_A_bound hp0 hp1 hCK s₀' hρm hρ0 hρl hF'b hhb
  have hBb : ∀ f, ‖Bf f‖ ≤ 1 * ((‖F‖ + ‖F‖) * Cg) * Cw := fun f => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hA0 : 0 ≤ (‖F‖ + ‖F‖) * Cg := (abs_nonneg _).trans (hAb 0)
    exact mul_le_mul (mul_le_mul (hΨ₁b _) (hAb _) (abs_nonneg _) zero_le_one) (hΨ₂b _)
      (abs_nonneg _) (by positivity)
  have hLi : Integrable (fun ω => Lf (X ω)) P' :=
    Integrable.of_bound (hLm.comp hXm).aestronglyMeasurable _ (Eventually.of_forall fun ω => hLb _)
  have hBi : Integrable (fun ω => Bf (X ω)) P' :=
    Integrable.of_bound (hBm.comp hXm).aestronglyMeasurable _ (Eventually.of_forall fun ω => hBb _)
  have hwi : Integrable (fun ω => ε' * Cg * wt (X ω)) P' :=
    (Integrable.of_bound (hwtm.comp hXm).aestronglyMeasurable Cw (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact (abs_of_nonneg (hwt0 r₀ y (X ω))).trans_le (hwtle r₀ y (X ω)))).const_mul _
  -- the bridge identity
  have hbr := fvqa_bridge hCK hWKP p hp0 hp1 P' (fun ω => fvqe_psig h (Z ω))
    (fvqe_isCorrBM_psig hZ h) (fvqc_sig h z) s₀' r₀ s₁ s₂ j ρ (by linarith) (by linarith) hρm hρ0
    hρl F' hF'm ⟨‖F‖, hF'b⟩ hh hhm ⟨Cg, hhb⟩ Ψ₁ Ψ₂ hΨ₁m hΨ₂m ⟨1, hΨ₁b⟩ ⟨Cw, hΨ₂b⟩ hloc₁ hloc₂
  have hpt : ∀ ω, Bf (X ω) =
      Ψ₁ (fvq_X (fvqc_sig h z) r₀ (fvqe_psig h (Z ω))) *
        (fvq_stayS s₀' s₁ s₂).indicator 1 (fvq_X (fvqc_sig h z) r₀ (fvqe_psig h (Z ω))) *
        (F' (fun i => fvq_X (fvqc_sig h z) r₀ (fvqe_psig h (Z ω)) (ρ i)) -
          fvq_KS p hp0 hp1 s₀' ρ s₁ s₂ F' (fvq_X (fvqc_sig h z) r₀ (fvqe_psig h (Z ω)) s₁)
            (fvq_X (fvqc_sig h z) r₀ (fvqe_psig h (Z ω)) s₂)) *
        hh (fvq_X (fvqc_sig h z) r₀ (fvqe_psig h (Z ω)) s₁,
          fvq_X (fvqc_sig h z) r₀ (fvqe_psig h (Z ω)) s₂) *
        Ψ₂ (fvq_X (fvqc_sig h z) r₀ (fvqe_psig h (Z ω))) := by
    intro ω
    rw [← fvqe_psig_X, hX]
    simp only [hBf, hA, fvqa_A]
    ring
  have hB0 : ∫ ω, Bf (X ω) ∂P' = 0 := by
    rw [integral_congr_ae (Eventually.of_forall hpt)]
    exact hbr
  have hLam : fvq_Lam P' Z G t R b α z y
      (fun f => fvqe_Phi hp0 hp1 τ a c F g t lmin (w, lam, κ, h) (fvq_win (1 - t) f)) =
      ∫ ω, (Lf (X ω) - Bf (X ω)) ∂P' := by
    rw [integral_sub hLi hBi, hB0, sub_zero]
    unfold fvq_Lam
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hX, hLf, hwt, hr₀]
  have hLam1 : fvq_Lam P' Z G t R b α z y (fun _ => 1) = ∫ ω, wt (X ω) ∂P' := by
    unfold fvq_Lam
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hX, hwt, hr₀, one_mul]
  rw [hLam, hLam1, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hwi (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hD _)

end FV
