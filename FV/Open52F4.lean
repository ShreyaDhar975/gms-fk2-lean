import FV.Open52F3

/-!
# FV §15 (`fvf_Core52`), part F4: (C-IV-b) the regularized interior event, sequentially

`fvqf_cell_ev`: along a sequence of selected intervals whose data converge (backwards paths
`W_n → w`, normalized endpoints `→ s < e`, fixed direction `h`, few `F`), if the normalized
limiting interval path `ẑ = fvqf_zhat w s e h` satisfies the regularity conditions
`fvqf_ConeOK` (strict cone end, box at `t`, prefix box at `1-t`, boundary length window, a
non-exceptional level `√α` at which the four strict conditions of
`lem:bulk-cone-continuity` hold), then eventually the embedded interior lies in `A_M^ℓ`
(`fvf_A`), satisfies the prefix conditions `fvqc_prefOK`, and `ℓ/√M ∈ [bl, bl⁻¹]`.

Ingredients: uniform convergence `fvqf_unif` (F2), the passage identities (F3), and
`bulk_cone_perturb` (`FV/Deterministic.lean`). The terminal cheeseburger cutoff uses the
running-maximum identity `fvqf_cB_terminal`.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- First coordinate of `ẑ`. -/
def fvqf_u (w : fvx_E 1) (s e : ℝ) (h : Bool) (r : ℝ) : ℝ := (fvqf_zhat w s e h r).1
/-- Second coordinate of `ẑ`. -/
def fvqf_v (w : fvx_E 1) (s e : ℝ) (h : Bool) (r : ℝ) : ℝ := (fvqf_zhat w s e h r).2

/-- **Regularity of the normalized limiting interval at level `√α`** (robust form: no
continuity of the passage functionals is needed). -/
def fvqf_ConeOK (w : fvx_E 1) (s e : ℝ) (h : Bool) (t R b α bl : ℝ) (K₀ : Set (ℝ × ℝ)) :
    Prop :=
  bl < fvqf_v w s e h 1 ∧ fvqf_v w s e h 1 < bl⁻¹ ∧
  fvqf_zhat w s e h t ∈ Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R ∧
  fvqf_zhat w s e h (1 - t) ∈ interior K₀ ∧
  (∀ r ∈ Icc (1 - t) t, 2 * Real.sqrt α < fvqf_u w s e h r) ∧
  (∀ r ∈ Icc 0 t, fvqf_u w s e h r ≤ 2 * Real.sqrt α → fvqf_v w s e h r < b / 16) ∧
  (∀ r ∈ Icc t 1, fvqf_u w s e h r ≤ 2 * Real.sqrt α → b / 2 < fvqf_v w s e h r) ∧
  (∀ r ∈ Icc t 1, fvqf_u w s e h r ≤ 2 * Real.sqrt α →
    ∀ r' ∈ Icc r 1, fvqf_v w s e h r - fvqf_v w s e h r' < b / 8)

lemma fvqf_zhat_cont (w : fvx_E 1) (s e : ℝ) (h : Bool) : Continuous (fvqf_zhat w s e h) := by
  unfold fvqf_zhat
  have h0 : Continuous fun r : ℝ => fvx_ev one_pos (s + r * (e - s)) w :=
    (fvx_ev_time_continuous one_pos w).comp (by fun_prop)
  have h1 : Continuous fun r : ℝ => (Real.sqrt (e - s))⁻¹ •
      (fvx_ev one_pos (s + r * (e - s)) w - fvx_ev one_pos s w) := by
    fun_prop
  cases h
  · exact continuous_swap.comp h1
  · exact h1

/-- `⌊√(αM)⌋/√M → √α` and `(⌊√(αM)⌋ + 1)/√M → √α`. -/
lemma fvqf_k_tendsto {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun j => (fvf_k (M j) α : ℝ) / Real.sqrt (M j)) atTop (𝓝 (Real.sqrt α)) ∧
    Tendsto (fun j => ((fvf_k (M j) α + 1 : ℕ) : ℝ) / Real.sqrt (M j)) atTop
      (𝓝 (Real.sqrt α)) := by
  have hinv : Tendsto (fun j => 1 / Real.sqrt (M j : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hM))).congr fun j => ?_
    simp [one_div]
  have hlo : Tendsto (fun j => Real.sqrt α - 1 / Real.sqrt (M j : ℝ)) atTop
      (𝓝 (Real.sqrt α)) := by simpa using tendsto_const_nhds.sub hinv
  have hhi : Tendsto (fun j => Real.sqrt α + 1 / Real.sqrt (M j : ℝ)) atTop
      (𝓝 (Real.sqrt α)) := by simpa using tendsto_const_nhds.add hinv
  have key : ∀ᶠ j in atTop, Real.sqrt α - 1 / Real.sqrt (M j : ℝ) ≤
      (fvf_k (M j) α : ℝ) / Real.sqrt (M j) ∧
      ((fvf_k (M j) α + 1 : ℕ) : ℝ) / Real.sqrt (M j) ≤ Real.sqrt α + 1 / Real.sqrt (M j : ℝ) ∧
      (fvf_k (M j) α : ℝ) / Real.sqrt (M j) ≤ Real.sqrt α ∧
      Real.sqrt α ≤ ((fvf_k (M j) α + 1 : ℕ) : ℝ) / Real.sqrt (M j) := by
    filter_upwards [hM.eventually_ge_atTop 1] with j hj
    have hM0 : (0 : ℝ) < M j := by exact_mod_cast hj
    have hs : 0 < Real.sqrt (M j : ℝ) := Real.sqrt_pos.2 hM0
    have e : Real.sqrt (α * M j) = Real.sqrt α * Real.sqrt (M j) := Real.sqrt_mul hα _
    have f1 := Nat.floor_le (Real.sqrt_nonneg (α * M j))
    have f2 := Nat.lt_floor_add_one (Real.sqrt (α * M j))
    unfold fvf_k
    rw [e] at f1 f2 ⊢
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']; linarith
    · rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']; linarith
    · rw [div_le_iff₀ hs]; linarith
    · rw [le_div_iff₀ hs]; linarith
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_⟩
  · filter_upwards [key] with j hj using hj.1
  · filter_upwards [key] with j hj using hj.2.2.1
  · filter_upwards [key] with j hj using hj.2.2.2
  · filter_upwards [key] with j hj using hj.2.1

/-- A strict bound on a compact set has a margin. -/
lemma fvqf_cpt_lt {β : Type*} [TopologicalSpace β] {K : Set β} (hK : IsCompact K) {g : β → ℝ}
    (hg : ContinuousOn g K) {c : ℝ} (h : ∀ x ∈ K, g x < c) : ∃ c' < c, ∀ x ∈ K, g x ≤ c' := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨c - 1, by linarith, fun x hx => by rw [he] at hx; simp at hx⟩
  · obtain ⟨x1, hx1, hmax⟩ := hK.exists_isMaxOn hne hg
    exact ⟨g x1, h x1 hx1, fun x hx => hmax hx⟩

lemma fvqf_cpt_gt {β : Type*} [TopologicalSpace β] {K : Set β} (hK : IsCompact K) {g : β → ℝ}
    (hg : ContinuousOn g K) {c : ℝ} (h : ∀ x ∈ K, c < g x) : ∃ c' > c, ∀ x ∈ K, c' ≤ g x := by
  obtain ⟨c', hc', hK'⟩ := fvqf_cpt_lt hK hg.neg (c := -c) fun x hx => by
    simp only [Pi.neg_apply, neg_lt_neg_iff]; exact h x hx
  exact ⟨-c', by linarith, fun x hx => by have := hK' x hx; simp only [Pi.neg_apply] at this; linarith⟩

/-- `ε`-closeness from uniform convergence. -/
lemma fvqf_unif_ev {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (h : TendstoUniformlyOn F f atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ r ∈ Icc (0 : ℝ) 1, |F j r - f r| < ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with j hj r hr
  rw [← Real.dist_eq, dist_comm]; exact hj r hr

/-- **(C-IV-b) The regularized interior event holds eventually.** -/
theorem fvqf_cell_ev {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {X : ℕ → Seq}
    (hNF : ∀ j k, Y (X j) k ≠ .flex) {h : Bool} {a b : ℕ → ℤ} (ha : ∀ j, 1 ≤ a j)
    (hab : ∀ j, a j < b j) (hb : ∀ j, b j ≤ 2 * n j) {l : ℕ → ℕ}
    (hE : ∀ j, fvqc_emb h (b j) (X j) ∈ fvf_hatE (b j - a j).toNat (l j)) {c : ℕ → ℝ}
    (hF : ∀ j, ∀ k ≤ (b j - a j).toNat, (fvf_F (fvqc_emb h (b j) (X j)) k : ℝ) ≤ c j)
    (hc : Tendsto (fun j => c j / Real.sqrt (n j)) atTop (𝓝 0)) {ν : ℝ}
    (hcν : ∀ᶠ j in atTop, c j ≤ (((b j - a j).toNat : ℕ) : ℝ) ^ ν / 2)
    {s e : ℝ} (hse : s < e)
    (hs : Tendsto (fun j => 1 - (b j : ℝ) / (2 * n j)) atTop (𝓝 s))
    (he : Tendsto (fun j => 1 - ((a j : ℝ) - 1) / (2 * n j)) atTop (𝓝 e))
    {w : fvx_E 1} (hW : Tendsto (fun j => fvt_W (n j) (X j)) atTop (𝓝 w))
    {t R bb α bl : ℝ} {K₀ : Set (ℝ × ℝ)} (ht : 1 / 2 < t) (ht1 : t < 1) (hα : 0 < α)
    (hbb : 0 < bb) (hOK : fvqf_ConeOK w s e h t R bb α bl K₀) :
    ∀ᶠ j in atTop, fvqc_emb h (b j) (X j) ∈ fvf_A (b j - a j).toNat (l j) t R bb α ν ∧
      fvqc_prefOK (b j - a j).toNat t ν K₀ (fvqc_emb h (b j) (X j)) ∧
      bl ≤ (l j : ℝ) / Real.sqrt ((b j - a j).toNat : ℕ) ∧
      (l j : ℝ) / Real.sqrt ((b j - a j).toNat : ℕ) ≤ bl⁻¹ := by
  obtain ⟨hbl1, hbl2, hRt, hK0, hbar, hb16, hb2, hb8⟩ := hOK
  set M : ℕ → ℕ := fun j => (b j - a j).toNat with hMdef
  set Xp : ℕ → Seq := fun j => fvqc_emb h (b j) (X j) with hXp
  set u := fvqf_u w s e h with hu
  set v := fvqf_v w s e h with hv
  have hucont : Continuous u := continuous_fst.comp (fvqf_zhat_cont w s e h)
  have hvcont : Continuous v := continuous_snd.comp (fvqf_zhat_cont w s e h)
  have ht0 : 0 ≤ t := by linarith
  set q := Real.sqrt α with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hα
  -- `M → ∞`
  have hlam := fvqf_lam_tendsto hn hab hs he
  have hMr : Tendsto (fun j => ((M j : ℕ) : ℝ)) atTop atTop := by
    have h2n : Tendsto (fun j => 2 * (n j : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop two_pos
    have hev := hlam.eventually (lt_mem_nhds (by linarith : (e - s) / 2 < e - s))
    refine tendsto_atTop_mono' atTop ?_ (h2n.const_mul_atTop (by linarith : 0 < (e - s) / 2))
    filter_upwards [hev, hn.eventually_ge_atTop 1] with j hj hj1
    have h1 : (1 : ℝ) ≤ n j := by exact_mod_cast hj1
    have : (0 : ℝ) < 2 * n j := by linarith
    rw [lt_div_iff₀ this] at hj
    simp only [hMdef]; linarith
  have hM : Tendsto M atTop atTop := tendsto_natCast_atTop_iff.1 hMr
  -- `c/√M → 0`
  have hcM : Tendsto (fun j => c j / Real.sqrt (M j) + 3 / Real.sqrt (M j)) atTop (𝓝 0) := by
    have h1 := hc.mul (fvqf_ratio_bdd hn hab hse hs he)
    rw [zero_mul] at h1
    have h1' : Tendsto (fun j => c j / Real.sqrt (M j)) atTop (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [hn.eventually_ge_atTop 1] with j hj
      have : 0 < Real.sqrt (n j : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hj)
      field_simp <;> rfl
    have h2 : Tendsto (fun j => 3 / Real.sqrt (M j : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hMr)).const_mul 3
      rw [mul_zero] at this
      refine this.congr fun j => ?_
      simp [div_eq_mul_inv]
    simpa using h1'.add h2
  have hsqM : Tendsto (fun j => Real.sqrt (M j : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hMr
  -- uniform convergence of the step paths
  have hUF := fvqf_unif hn hNF ha hab hb hE hF hc hse hs he hW (fun j => fvqf_iF (M j))
    (fun j r hr => fvqf_iF_spec hr)
  have hUC := fvqf_unif hn hNF ha hab hb hE hF hc hse hs he hW
    (fun j => fvqf_iC (M j) (fvf_m (M j) t) t) (fun j r hr => fvqf_iC_spec ht0 ht1.le hr)
  have hUF1 : TendstoUniformlyOn (fun j r => (fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) r).1)
      u atTop (Icc 0 1) := uniformContinuous_fst.comp_tendstoUniformlyOn hUF
  have hUF2 : TendstoUniformlyOn (fun j r => (fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) r).2)
      v atTop (Icc 0 1) := uniformContinuous_snd.comp_tendstoUniformlyOn hUF
  have hUC1 : TendstoUniformlyOn
      (fun j r => (fvqf_sp (Xp j) (M j) (fvqf_iC (M j) (fvf_m (M j) t) t) r).1)
      u atTop (Icc 0 1) := uniformContinuous_fst.comp_tendstoUniformlyOn hUC
  have hUC2 : TendstoUniformlyOn
      (fun j r => (fvqf_sp (Xp j) (M j) (fvqf_iC (M j) (fvf_m (M j) t) t) r).2)
      v atTop (Icc 0 1) := uniformContinuous_snd.comp_tendstoUniformlyOn hUC
  obtain ⟨hk1, hk2⟩ := fvqf_k_tendsto hM hα.le
  -- margins on compact sets
  have hKb : IsCompact (Icc 0 t ∩ {r | u r ≤ 2 * q}) :=
    isCompact_Icc.inter_right (isClosed_le hucont continuous_const)
  have hKc : IsCompact (Icc t 1 ∩ {r | u r ≤ 2 * q}) :=
    isCompact_Icc.inter_right (isClosed_le hucont continuous_const)
  have hKd : IsCompact {p : ℝ × ℝ | p.1 ∈ Icc t 1 ∧ u p.1 ≤ 2 * q ∧ p.2 ∈ Icc p.1 1} := by
    refine ((isCompact_Icc (a := t) (b := 1)).prod (isCompact_Icc (a := t) (b := 1))).of_isClosed_subset ?_ ?_
    · show IsClosed ((Prod.fst ⁻¹' Icc t 1) ∩ ({p : ℝ × ℝ | u p.1 ≤ 2 * q} ∩
        ({p : ℝ × ℝ | p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ 1})))
      exact (isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_le (hucont.comp continuous_fst) continuous_const).inter
          ((isClosed_le continuous_fst continuous_snd).inter
            (isClosed_le continuous_snd continuous_const)))
    · rintro p ⟨h1, -, h2⟩
      exact ⟨h1, ⟨h1.1.trans h2.1, h2.2⟩⟩
  obtain ⟨mb, hmb, hmbK⟩ := fvqf_cpt_lt hKb hvcont.continuousOn (c := bb / 16)
    fun r hr => hb16 r hr.1 hr.2
  obtain ⟨mc, hmc, hmcK⟩ := fvqf_cpt_gt hKc hvcont.continuousOn (c := bb / 2)
    fun r hr => hb2 r hr.1 hr.2
  obtain ⟨md, hmd, hmdK⟩ := fvqf_cpt_lt hKd
    ((hvcont.comp continuous_fst).sub (hvcont.comp continuous_snd)).continuousOn (c := bb / 8)
    fun p hp => hb8 p.1 hp.1 hp.2.1 p.2 hp.2.2
  obtain ⟨mu, hmu, hmuK⟩ := fvqf_cpt_gt isCompact_Icc hucont.continuousOn
    (c := 2 * q) (K := Icc (1 - t) t) hbar
  set ε := min (min ((bb / 16 - mb) / 2) ((mc - bb / 2) / 2))
    (min (min ((bb / 8 - md) / 3) ((mu - 2 * q) / 4)) (q / 4)) with hε
  have hε0 : 0 < ε := by
    simp only [hε, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  have hε1 : ε ≤ (bb / 16 - mb) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ (mc - bb / 2) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ (bb / 8 - md) / 3 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε4 : ε ≤ (mu - 2 * q) / 4 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε5 : ε ≤ q / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set cdd := md + 2 * ε with hcdd
  have hcdd' : cdd < bb / 8 := by rw [hcdd]; linarith
  -- eventual facts
  have EF1 := fvqf_unif_ev hUF1 hε0
  have EF2 := fvqf_unif_ev hUF2 hε0
  have EC1 := fvqf_unif_ev hUC1 hε0
  have EC2 := fvqf_unif_ev hUC2 hε0
  have Eq1 := (Metric.tendsto_nhds.1 hk1) ε hε0
  have Eq2 := (Metric.tendsto_nhds.1 hk2) ε hε0
  have E6 := (hUF.tendsto_at (show t ∈ Icc (0 : ℝ) 1 from ⟨ht0, ht1.le⟩)).eventually
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hRt)
  have E7 := (hUF.tendsto_at (show 1 - t ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)).eventually
    (mem_interior_iff_mem_nhds.1 hK0)
  have E8 := ((continuous_snd.tendsto _).comp
    (hUF.tendsto_at (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩))).eventually
    (isOpen_Ioo.mem_nhds ⟨hbl1, hbl2⟩)
  have E10 := hsqM.eventually_ge_atTop (2 / ((bb / 16 - mb) / 2))
  have E11 := (by simpa using hcM.const_mul 2 :
    Tendsto (fun j => 2 * (c j / Real.sqrt (M j) + 3 / Real.sqrt (M j))) atTop (𝓝 0)).eventually
    (gt_mem_nhds (show (0 : ℝ) < bb / 8 - cdd by linarith))
  filter_upwards [EF1, EF2, EC1, EC2, Eq1, Eq2, E6, E7, E8, E10, E11, hcν,
    hM.eventually_ge_atTop 1] with j hF1 hF2 hC1 hC2 hq1 hq2 hboxj hKj hblj hbig1 hbig2 hcνj hM1
  rw [Real.dist_eq] at hq1 hq2
  -- unfold the step-path values
  have hEj : Xp j ∈ fvf_hatE (M j) (l j) := hE j
  have hNFj : ∀ k, Y (Xp j) k ≠ .flex := fvqc_NF_emb (hNF j)
  have hM0 : (0 : ℝ) < M j := by exact_mod_cast hM1
  have hsM : 0 < Real.sqrt (M j : ℝ) := Real.sqrt_pos.2 hM0
  have hFj : ∀ i ≤ M j, (fvf_F (Xp j) i : ℝ) ≤ c j := hF j
  have hFν : ∀ i ≤ M j, (fvf_F (Xp j) i : ℝ) ≤ (M j : ℝ) ^ ν / 2 :=
    fun i hi => (hFj i hi).trans hcνj
  have hMν : 0 ≤ (M j : ℝ) ^ ν := Real.rpow_nonneg hM0.le _
  set k := fvf_k (M j) α with hk
  obtain ⟨hr1, hr2', hr3, hr4⟩ := fvqf_rho_spec hEj hM1 ht0 ht1 k
  obtain ⟨hrP, hridx, hrmem⟩ := fvqf_rPass_eq hEj hM1 ht0 ht1 k
  obtain ⟨hsval, hsmem⟩ := fvqf_sPass_eq (X := Xp j) ht0 hM1 k
  set ρ := fvf_rho (Xp j) (M j) (fvf_m (M j) t) k with hρ
  set rs := max t ((ρ : ℝ) / M j) with hrs
  have hmM : fvf_m (M j) t < M j := lt_of_le_of_lt hr1 hr2'
  have hB : (bb * Real.sqrt (M j) / 8) - 1 < (fvf_B (M j) bb : ℝ) :=
    by have := Nat.lt_floor_add_one (bb * Real.sqrt (M j) / 8); unfold fvf_B; linarith
  -- the terminal passage point `rs`
  have hrs1 : rs ∈ Icc (0 : ℝ) 1 := ⟨ht0.trans hrmem.1.1, hrmem.1.2⟩
  have hu_rs : u rs ≤ 2 * q := by
    have h1 : (fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) rs).1 ≤ (k : ℝ) / Real.sqrt (M j) := hrmem.2
    have h2 := hF1 rs hrs1
    rw [abs_lt] at h2 hq1
    linarith
  have hv_rs : mc ≤ v rs := hmcK rs ⟨hrmem.1, hu_rs⟩
  have hCρ : bb / 2 * Real.sqrt (M j) ≤ fvf_C (Xp j) ρ := by
    have h2 := hF2 rs hrs1
    rw [abs_lt] at h2
    have h3 : bb / 2 < (fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) rs).2 := by linarith
    rw [fvqf_sp_snd, hridx, lt_div_iff₀ hsM] at h3
    exact h3.le
  have hddj : ∀ r ∈ Icc (rPass (fun r => (fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) r).1) t
      ((k : ℝ) / Real.sqrt (M j))) 1,
      (fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) (rPass (fun r => (fvqf_sp (Xp j) (M j)
        (fvqf_iF (M j)) r).1) t ((k : ℝ) / Real.sqrt (M j)))).2 -
        (fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) r).2 < cdd := by
    rw [hrP]
    intro r hr
    have hr1' : r ∈ Icc (0 : ℝ) 1 := ⟨hrs1.1.trans hr.1, hr.2⟩
    have h1 : v rs - v r ≤ md := hmdK (rs, r) ⟨hrmem.1, hu_rs, hr⟩
    have h2 : |(fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) rs).2 - v rs| < ε := hF2 rs hrs1
    have h3 : |(fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) r).2 - v r| < ε := hF2 r hr1'
    rw [abs_lt] at h2 h3
    linarith
  have hdd' : ∀ i, ρ ≤ i → i ≤ M j → (fvf_C (Xp j) ρ : ℝ) - fvf_C (Xp j) i ≤
      cdd * Real.sqrt (M j) :=
    fun i h1 h2 => (fvqf_drawdown hEj hM1 ht0 ht1 k hddj i h1 h2).le
  have hcB := fvqf_cB_terminal hEj hNFj hr2'.le (a := (fvf_B (M j) bb : ℤ))
    (Nat.cast_nonneg _) hFj hdd' (by
      push_cast
      have h1 : (2 * c j + 6) / Real.sqrt (M j) < bb / 8 - cdd := by
        rw [show (2 * c j + 6) / Real.sqrt (M j) =
          2 * (c j / Real.sqrt (M j) + 3 / Real.sqrt (M j)) by ring]
        exact hbig2
      rw [div_lt_iff₀ hsM] at h1
      nlinarith)
  -- early passage
  have hsig : (fvf_C (Xp j) (fvf_sigma (Xp j) (fvf_m (M j) t) k - 1) : ℝ) ≤
      (fvf_B (M j) bb : ℝ) / 2 := by
    set sp := sPass (fun r => (fvqf_sp (Xp j) (M j) (fvqf_iC (M j) (fvf_m (M j) t) t) r).1) t
      ((k : ℝ) / Real.sqrt (M j)) with hsp
    have hsp1 : sp ∈ Icc (0 : ℝ) 1 := ⟨hsmem.1.1, hsmem.1.2.trans ht1.le⟩
    have hu_sp : u sp ≤ 2 * q := by
      have h1 : (fvqf_sp (Xp j) (M j) (fvqf_iC (M j) (fvf_m (M j) t) t) sp).1 ≤
          (k : ℝ) / Real.sqrt (M j) := hsmem.2
      have h2 := hC1 sp hsp1
      rw [abs_lt] at h2 hq1
      linarith
    have hv_sp : v sp ≤ mb := hmbK sp ⟨hsmem.1, hu_sp⟩
    have h3 := hC2 sp hsp1
    rw [abs_lt] at h3
    have h4 : (fvqf_sp (Xp j) (M j) (fvqf_iC (M j) (fvf_m (M j) t) t) sp).2 <
        bb / 16 - (bb / 16 - mb) / 2 := by linarith
    rw [hsval, div_lt_iff₀ hsM] at h4
    have h5 : 2 / ((bb / 16 - mb) / 2) ≤ Real.sqrt (M j) := hbig1
    have hpos : 0 < (bb / 16 - mb) / 2 := by linarith
    rw [div_le_iff₀ hpos] at h5
    linarith
  refine ⟨⟨⟨hEj, ?_, ?_, ?_, ?_, hsig, ?_⟩, ?_, hCρ, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hEj.1]; exact_mod_cast hmM
  · have hb' : fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) t ∈ Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R := hboxj
    obtain ⟨⟨h1, h2⟩, -⟩ := hb'
    rw [fvqf_sp_fst, lt_div_iff₀ hsM] at h1
    rw [fvqf_sp_fst, div_lt_iff₀ hsM] at h2
    exact ⟨h1.le, h2.le⟩
  · have hb' : fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) t ∈ Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R := hboxj
    obtain ⟨-, ⟨h1, h2⟩⟩ := hb'
    rw [fvqf_sp_snd, lt_div_iff₀ hsM] at h1
    rw [fvqf_sp_snd, div_lt_iff₀ hsM] at h2
    exact ⟨h1.le, h2.le⟩
  · refine fvqf_barrier (X := Xp j) (M := M j) (k := k) ht.le hM1 ?_
    intro r hr
    obtain ⟨hr0, hr1⟩ := hr
    have hr1' : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1 := hmuK r ⟨hr0, hr1⟩
    have h2 := hF1 r hr1'
    rw [abs_lt] at h2 hq2
    linarith
  · intro i hi; linarith [hFν i (hi.trans hmM.le)]
  · rw [hEj.1]; exact_mod_cast hr2'
  · linarith [hFν ρ hr2'.le]
  · rw [hEj.1, ENat.toNat_natCast]; exact_mod_cast hcB
  · have : fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) (1 - t) =
        ((fvq_h (Sheffield.segment (Xp j) (-(fvq_j0 (M j) t : ℤ)) (-1)) : ℝ) / Real.sqrt (M j),
          (fvq_c (Sheffield.segment (Xp j) (-(fvq_j0 (M j) t : ℤ)) (-1)) : ℝ) /
            Real.sqrt (M j)) := by
      ext
      · rw [fvqf_sp_fst]; rfl
      · rw [fvqf_sp_snd]; rfl
    rw [← this]; exact hKj
  · intro i hi
    exact hFν i (hi.trans (fvqc_j0_le (by linarith)))
  · have h' : (fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) 1).2 ∈ Ioo bl bl⁻¹ := hblj
    rw [fvqf_sp_snd, show fvqf_iF (M j) 1 = M j by simp [fvqf_iF], (fvqf_HC_M hEj).2] at h'
    exact h'.1.le
  · have h' : (fvqf_sp (Xp j) (M j) (fvqf_iF (M j)) 1).2 ∈ Ioo bl bl⁻¹ := hblj
    rw [fvqf_sp_snd, show fvqf_iF (M j) 1 = M j by simp [fvqf_iF], (fvqf_HC_M hEj).2] at h'
    exact h'.2.le

end FV
