import FV.Open52F4

/-!
# FV §15 (`fvf_Core52`), part F5: (C-IV-b) the deterministic sequential property

`fvqf_det_all`: let `n_j → ∞` and let `ω_j` be words with no unresolved flexible order, in the
empty-word event `E_{n_j}`, and outside the two-colour few-`F` bad event `badF2(n_j, ν')`
(`ν' < ν`, `ν' < 1/2`). If `W_{n_j}(ω_j) → w` and the discrete marks
`fvt_flexMark n_j ω_j win → (s, e, d)` with `s < e`, `d ∈ {1,2}`, and the limiting normalized
interval satisfies `fvqf_ConeOK` and `θ∞ ∈ interior Sθ`, then eventually
`ω_j ∈ fvqc_Reg (n_j) win t R b α ν Sθ K₀ bl`.

`fvqf_det` is the form consumed by `fvqc_reg_prob` (words violating the side conditions are
allowed; then the disjunction holds trivially).

Ingredients: (C-I) `fvqc_sel_of_nonempty`, `fvqc_mark_of_sel` (window centre off the lattice),
(C-II) `fvqf_W_int`, `fvqc_theta_eq_thetaE`, few `F` `fvqc_F_emb_le`, and `fvqf_cell_ev`.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- The limit of `θ = (w, λ, κ, h)` along the selected intervals. -/
def fvqf_thetaLim (w : fvx_E 1) (s e : ℝ) (h : Bool) : fvqc_Θ :=
  (Real.sqrt 2 • fvx_ev one_pos s w, 2 * (e - s), 2 * (1 - s), h)

lemma fvqf_ev_shift {P : ℕ → Prop} (J : ℕ) (h : ∀ᶠ j in atTop, P (j + J)) :
    ∀ᶠ j in atTop, P j := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N + J, fun j hj => ?_⟩
  have := hN (j - J) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

lemma fvqf_eval_cont : Continuous fun p : fvx_E 1 × ℝ => fvx_ev one_pos p.2 p.1 :=
  continuous_eval.comp (continuous_fst.prodMk
    ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp continuous_snd))

/-- `(2n)^{ν'}/√n → 0` for `ν' < 1/2`. -/
lemma fvqf_c_tendsto {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν' : ℝ} (hν' : ν' < 1 / 2) :
    Tendsto (fun j => ((2 * n j : ℕ) : ℝ) ^ ν' / Real.sqrt (n j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 2 - ν'))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have h2 := (h1.comp (tendsto_natCast_atTop_atTop.comp hn)).const_mul ((2 : ℝ) ^ ν')
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hn.eventually_ge_atTop 1] with j hj
  have hn0 : (0 : ℝ) < n j := by exact_mod_cast hj
  simp only [Function.comp]
  push_cast
  rw [Real.mul_rpow (by norm_num) hn0.le, Real.sqrt_eq_rpow, mul_div_assoc,
    ← Real.rpow_sub hn0]
  congr 2; ring

/-- `(2n)^{ν'} ≤ M^ν/2` eventually, when `M/(2n) → L > 0`, `0 ≤ ν`, `ν' < ν`. -/
lemma fvqf_cν {n M : ℕ → ℕ} (hn : Tendsto n atTop atTop) {L : ℝ} (hL : 0 < L)
    (hlam : Tendsto (fun j => (M j : ℝ) / (2 * n j)) atTop (𝓝 L)) {ν ν' : ℝ} (hν0 : 0 ≤ ν)
    (hν' : ν' < ν) :
    ∀ᶠ j in atTop, ((2 * n j : ℕ) : ℝ) ^ ν' ≤ (M j : ℝ) ^ ν / 2 := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-(ν - ν'))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have h2n : Tendsto (fun j => ((2 * n j : ℕ) : ℝ)) atTop atTop := by
    have : Tendsto (fun j => 2 * n j) atTop atTop :=
      tendsto_id.const_mul_atTop' (by norm_num) |>.comp hn
    exact tendsto_natCast_atTop_atTop.comp this
  have hpos : 0 < (L / 2) ^ ν / 2 := by positivity
  filter_upwards [(h1.comp h2n).eventually (gt_mem_nhds hpos),
    hlam.eventually (lt_mem_nhds (by linarith : L / 2 < L)), hn.eventually_ge_atTop 1]
    with j hj hjM hj1
  simp only [Function.comp] at hj
  have hj1' : (1 : ℝ) ≤ n j := by exact_mod_cast hj1
  have hn0 : (0 : ℝ) < ((2 * n j : ℕ) : ℝ) := by push_cast; linarith
  have hM : L / 2 * ((2 * n j : ℕ) : ℝ) ≤ M j := by
    have h2 : (0 : ℝ) < 2 * n j := by linarith
    rw [lt_div_iff₀ h2] at hjM
    push_cast; linarith
  have hMν : (L / 2) ^ ν * ((2 * n j : ℕ) : ℝ) ^ ν ≤ (M j : ℝ) ^ ν := by
    rw [← Real.mul_rpow (by linarith) hn0.le]
    exact Real.rpow_le_rpow (by positivity) hM hν0
  have hsplit : ((2 * n j : ℕ) : ℝ) ^ ν' =
      ((2 * n j : ℕ) : ℝ) ^ (-(ν - ν')) * ((2 * n j : ℕ) : ℝ) ^ ν := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  rw [hsplit]
  have h3 : 0 ≤ ((2 * n j : ℕ) : ℝ) ^ ν := Real.rpow_nonneg hn0.le _
  nlinarith

/-- Convergence of `θ` along the selected intervals. -/
lemma fvqf_theta_tendsto {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {X : ℕ → Seq}
    (hNF : ∀ j k, Y (X j) k ≠ .flex) {h : Bool} {a b : ℕ → ℤ} (ha : ∀ j, 1 ≤ a j)
    (hab : ∀ j, a j < b j) (hb : ∀ j, b j ≤ 2 * n j) {s e : ℝ}
    (hs : Tendsto (fun j => 1 - (b j : ℝ) / (2 * n j)) atTop (𝓝 s))
    (he : Tendsto (fun j => 1 - ((a j : ℝ) - 1) / (2 * n j)) atTop (𝓝 e))
    {w : fvx_E 1} (hW : Tendsto (fun j => fvt_W (n j) (X j)) atTop (𝓝 w)) :
    Tendsto (fun j => fvqc_theta (n j) h (a j) (b j) (X j)) atTop
      (𝓝 (fvqf_thetaLim w s e h)) := by
  have hi := fvqf_inv2n hn
  have hn1 := hn.eventually_ge_atTop 1
  have hl : Tendsto (fun j => ((b j : ℝ) - a j) / n j) atTop (𝓝 (2 * (e - s))) := by
    have h0 := ((he.sub hs).sub hi).const_mul 2
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hn1] with j hj
    have hn0 : (0 : ℝ) < n j := by exact_mod_cast hj
    field_simp; ring
  have hk : Tendsto (fun j => ((b j : ℝ) - 1) / n j) atTop (𝓝 (2 * (1 - s))) := by
    have h0 := ((hs.const_sub 1).sub hi).const_mul 2
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hn1] with j hj
    have hn0 : (0 : ℝ) < n j := by exact_mod_cast hj
    field_simp; ring
  have hw : Tendsto (fun j => (Real.sqrt (n j))⁻¹ • GMS.Dint (X j) (b j - 1)) atTop
      (𝓝 (Real.sqrt 2 • fvx_ev one_pos s w)) := by
    have hsi := hs.add hi
    rw [add_zero] at hsi
    have h0 := ((fvqf_eval_cont.tendsto (w, s)).comp (hW.prodMk_nhds hsi)).const_smul
      (Real.sqrt 2)
    refine h0.congr' ?_
    filter_upwards [hn1] with j hj
    have hn0 : (0 : ℝ) < n j := by exact_mod_cast hj
    have hb1 : 0 ≤ b j - 1 := by have := ha j; have := hab j; omega
    have hb2 : b j - 1 ≤ 2 * n j := by have := hb j; omega
    simp only [Function.comp]
    have e1 : 1 - (b j : ℝ) / (2 * n j) + 1 / (2 * n j) = 1 - ((b j - 1 : ℤ) : ℝ) / (2 * n j) := by
      push_cast; ring
    rw [e1, fvqf_W_int hj (hNF j) hb1 hb2, smul_smul]
    congr 1
    have e2 : ((2 * n j : ℕ) : ℝ) = 2 * n j := by push_cast; ring
    rw [e2, Real.sqrt_mul (by norm_num)]
    have h2 : 0 < Real.sqrt 2 := by positivity
    have h3 : 0 < Real.sqrt (n j) := Real.sqrt_pos.2 hn0
    field_simp
  exact hw.prodMk_nhds (hl.prodMk_nhds (hk.prodMk_nhds tendsto_const_nhds))

/-- **(C-IV-b) The deterministic sequential property**, all-terms form. -/
theorem fvqf_det_all {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win)
    (hoff : ∀ n, 1 ≤ n → fvqc_offLattice n win.2.2) {t R bb α ν ν' bl : ℝ} {Sθ : Set fvqc_Θ}
    {K₀ : Set (ℝ × ℝ)} (ht : 1 / 2 < t) (ht1 : t < 1) (hα : 0 < α) (hbb : 0 < bb)
    (hν0 : 0 ≤ ν) (hν' : ν' < ν) (hν'2 : ν' < 1 / 2)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ω : ℕ → Seq} (hNF : ∀ j, VC.NF (ω j))
    (hEmp : ∀ j, ω j ∈ EmptyEvent (n j)) (hbad : ∀ j, ω j ∉ fvqc_badF2 (n j) ν')
    {w : fvx_E 1} {s e d : ℝ} (hse : s < e) (hd : d = 1 ∨ d = 2)
    (hOK : fvqf_ConeOK w s e (decide (d = 1)) t R bb α bl K₀)
    (hθ : fvqf_thetaLim w s e (decide (d = 1)) ∈ interior Sθ)
    (hW : Tendsto (fun j => fvt_W (n j) (ω j)) atTop (𝓝 w))
    (hmk : Tendsto (fun j => fvt_flexMark (n j) (ω j) win) atTop (𝓝 (s, e, d))) :
    ∀ᶠ j in atTop, ω j ∈ fvqc_Reg (n j) win t R bb α ν Sθ K₀ bl := by
  have hd3 : Tendsto (fun j => (fvt_flexMark (n j) (ω j) win).2.2) atTop (𝓝 d) :=
    ((continuous_snd.comp continuous_snd).tendsto (s, e, d)).comp hmk
  have hd0 : ∀ᶠ j in atTop, dist (fvt_flexMark (n j) (ω j) win).2.2 d < 1 / 2 :=
    (Metric.tendsto_nhds.1 hd3) (1 / 2) (by norm_num)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 (hd0.and (hn.eventually_ge_atTop 1))
  have hne : ∀ j, {c | fvt_inWin win c ∧
      c ∈ fvt_flexCand (n (j + J₀)) (ω (j + J₀))}.Nonempty := by
    intro j
    by_contra hC
    have h1 := (hJ₀ (j + J₀) (by omega)).1
    rw [fvt_flexMark, fvt_markOf, if_neg hC, Real.dist_eq] at h1
    rcases hd with rfl | rfl <;> norm_num at h1
  have hsel : ∀ j, ∃ (h : Bool) (a b : ℤ) (l : ℕ),
      ω (j + J₀) ∈ fvqc_sel (n (j + J₀)) win h a b l :=
    fun j => fvqc_sel_of_nonempty (hJ₀ (j + J₀) (by omega)).2 hw (hne j)
  choose H A B L hHABL using hsel
  have hn1 : ∀ j, 1 ≤ n (j + J₀) := fun j => (hJ₀ (j + J₀) (by omega)).2
  have hmark : ∀ j, fvt_flexMark (n (j + J₀)) (ω (j + J₀)) win =
      (1 - (B j : ℝ) / (2 * n (j + J₀)), 1 - ((A j : ℝ) - 1) / (2 * n (j + J₀)),
        if H j then 1 else 2) :=
    fun j => fvqc_mark_of_sel (hn1 j) hw (hoff _ (hn1 j)) (hHABL j)
  have hH : ∀ j, H j = decide (d = 1) := by
    intro j
    have h1 := (hJ₀ (j + J₀) (by omega)).1
    rw [hmark j, Real.dist_eq] at h1
    rcases Bool.eq_false_or_eq_true (H j) with hh | hh <;>
      rcases hd with rfl | rfl <;> simp only [hh, if_true, if_false, Bool.false_eq_true] at h1 ⊢ <;> norm_num at h1 <;> simp
  have hsel' : ∀ j, ω (j + J₀) ∈ fvqc_sel (n (j + J₀)) win (decide (d = 1)) (A j) (B j) (L j) :=
    fun j => hH j ▸ hHABL j
  have hp := fun j => fvqc_sel_props (hsel' j)
  have ha : ∀ j, 1 ≤ A j := fun j => (hp j).2.2.2.2.1
  have hab : ∀ j, A j < B j := fun j => (hp j).2.2.1.1
  have hb : ∀ j, B j ≤ 2 * (n (j + J₀) : ℤ) := fun j =>
    (fvqc_inWin_bounds (hn1 j) hw (hp j).2.2.2.2.2.1).2.2.le
  have hE : ∀ j, fvqc_emb (decide (d = 1)) (B j) (ω (j + J₀)) ∈
      fvf_hatE (B j - A j).toNat (L j) := fun j =>
    fvqc_emb_hatE (hab j) (hp j).2.2.2.2.2.2.2.1
  have hn' : Tendsto (fun j => n (j + J₀)) atTop atTop := (tendsto_add_atTop_iff_nat J₀).2 hn
  have hmk' := (tendsto_add_atTop_iff_nat J₀).2 hmk
  have hs : Tendsto (fun j => 1 - (B j : ℝ) / (2 * n (j + J₀))) atTop (𝓝 s) := by
    have := (continuous_fst.tendsto (s, e, d)).comp hmk'
    refine this.congr fun j => ?_
    simp only [Function.comp, hmark j]
  have he : Tendsto (fun j => 1 - ((A j : ℝ) - 1) / (2 * n (j + J₀))) atTop (𝓝 e) := by
    have := ((continuous_fst.comp continuous_snd).tendsto (s, e, d)).comp hmk'
    refine this.congr fun j => ?_
    simp only [Function.comp, hmark j]
  have hW' := (tendsto_add_atTop_iff_nat J₀).2 hW
  have hNF' : ∀ j k, Y (ω (j + J₀)) k ≠ .flex := fun j => hNF (j + J₀)
  have hF : ∀ j, ∀ k ≤ (B j - A j).toNat,
      (fvf_F (fvqc_emb (decide (d = 1)) (B j) (ω (j + J₀))) k : ℝ) ≤
        ((2 * n (j + J₀) : ℕ) : ℝ) ^ ν' := by
    intro j k hk
    have := ha j; have := hab j; have := hb j
    exact fvqc_F_emb_le (hbad (j + J₀)) _ (by omega) (by omega) (by omega)
  have hlam := fvqf_lam_tendsto hn' hab hs he
  have hcell := fvqf_cell_ev hn' hNF' ha hab hb hE hF (fvqf_c_tendsto hn' hν'2)
    (fvqf_cν hn' (by linarith : 0 < e - s) hlam hν0 hν') hse hs he hW' ht ht1 hα hbb hOK
  have hth := fvqf_theta_tendsto (h := decide (d = 1)) hn' hNF' ha hab hb hs he hW'
  have hθev := hth.eventually (mem_interior_iff_mem_nhds.1 hθ)
  apply fvqf_ev_shift J₀
  filter_upwards [hcell, hθev] with j hj hθj
  simp only [fvqc_Reg, mem_iUnion]
  refine ⟨decide (d = 1), A j, B j, L j, hsel' j, hEmp _, ?_, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2⟩
  rw [← fvqc_theta_eq_thetaE (hab j) (hE j) (hNF _)]
  exact hθj

end FV
