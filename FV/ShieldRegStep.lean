import FV.ShieldRegTime

/-!
# FV §7.2: advancing by a block of hamburger records; one trial of Proposition `shield-regularize`
-/

open Sheffield MeasureTheory ProbabilityTheory Set
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)
open scoped Classical ENNReal

noncomputable section

namespace FV

lemma fvd_R_count_H_allC {l : List Demand} (h : ∀ o ∈ l, o = .ord .C) : l.count (.ord .H) = 0 :=
  List.count_eq_zero.2 fun hm => by have := h _ hm; cases this

lemma fvd_R_count_C_allC {l : List Demand} (h : ∀ o ∈ l, o = .ord .C) :
    l.count (.ord .C) = l.length :=
  List.count_eq_length.2 fun o hm => (h o hm).symm

lemma fvd_R_flex_allC {l : List Demand} (h : ∀ o ∈ l, o = .ord .C) : Demand.flex ∉ l :=
  fun hm => by have := h _ hm; cases this

lemma fvd_R_run_countH {y : List Demand} (h : ∀ o ∈ y, o = .ord .C) (s : List Burger) :
    (fvd_R_run s y).1.count .H = s.count .H := by
  induction y generalizing s with
  | nil => rfl
  | cons o os ih =>
    have ho := h o (by simp)
    have hos : ∀ o ∈ os, o = .ord .C := fun o hm => h o (List.mem_cons_of_mem _ hm)
    subst ho
    rcases hext : extractLast (Demand.ord .C).fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, hext]; exact ih hos s
    · simp only [fvd_R_run, hext]
      obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
      cases b <;> simp [Demand.fills] at hP
      rw [ih hos s', hc .H]; simp

/-- **Advancing by `d` hamburger records** from a shielded time `t < J`. -/
lemma fvd_R_adv {X : Seq} {t d : ℕ} (ht : t < Jtime X)
    (hS : fvd_shieldOK (window X (-(Jtime X : ℤ)) (-(t : ℤ) - 1)).burgers (fvd_R_obs X t) = true)
    (hd1 : 1 ≤ d) (hd : d ≤ fvd_hf (fvd_R_obs X t)) :
    1 ≤ GMS.FK2.JH (shiftBy (-(t : ℤ)) X) d ∧
      t + GMS.FK2.JH (shiftBy (-(t : ℤ)) X) d < Jtime X ∧
      fvd_hf (fvd_R_obs X (t + GMS.FK2.JH (shiftBy (-(t : ℤ)) X) d)) =
        fvd_hf (fvd_R_obs X t) - d ∧
      ((fvd_cf (fvd_R_obs X (t + GMS.FK2.JH (shiftBy (-(t : ℤ)) X) d)) : ℤ) =
        fvd_cf (fvd_R_obs X t) - GMS.FK2.LH (shiftBy (-(t : ℤ)) X) d) ∧
      (fvd_R_obs X (t + GMS.FK2.JH (shiftBy (-(t : ℤ)) X) d)).count (.ord .H) =
        (fvd_R_obs X t).count (.ord .H) - d ∧
      (fvd_R_obs X t).count (.ord .C) ≤
        (fvd_R_obs X (t + GMS.FK2.JH (shiftBy (-(t : ℤ)) X) d)).count (.ord .C) +
          GMS.FK2.NC (shiftBy (-(t : ℤ)) X) (GMS.FK2.JH (shiftBy (-(t : ℤ)) X) d) ∧
      GMS.FK2.NC (shiftBy (-(t : ℤ)) X) (GMS.FK2.JH (shiftBy (-(t : ℤ)) X) d) ≤
        fvd_cf (fvd_R_obs X t) := by
  set W := shiftBy (-(t : ℤ)) X
  set x := fvd_R_obs X t
  obtain ⟨hJo, hFF⟩ := fvd_R_fwd ht hS
  have hdo : d < fvd_o x := by
    have := fvd_R_hf_le_count x; unfold fvd_o; omega
  have hJo1 : 1 ≤ GMS.FK2.JH W (fvd_o x) := by
    have : GMS.FK2.JH W (fvd_o x) = Jtime X - t := hJo
    omega
  have hlt := fvd_R_JH_strictMono hd1 hdo hJo1
  have hn1 := (fvd_R_JH_mono hd1 hdo.le hJo1).1
  set n := GMS.FK2.JH W d
  have hJo' : GMS.FK2.JH W (fvd_o x) = Jtime X - t := hJo
  have hos := fvd_R_osplit X (t := t) (j := t + n) (by omega)
  rw [Nat.add_sub_cancel_left] at hos
  set sb := (window W (-(n : ℤ)) (-1)).burgers
  have hsbH : sb.count .H = d := fvd_R_JH_spec' hn1
  have hsbS : fvd_shieldOK sb x = true := by
    have ho : fvd_o x ≠ 0 := by have := fvd_R_o_pos x; omega
    have h2 := hFF.2
    simp only [fvd_Wm, if_neg ho] at h2
    obtain ⟨u, hu⟩ := fvd_R_burgers_suffix W hlt.le
    change fvd_shieldOK (window W (-(GMS.FK2.JH W (fvd_o x) : ℤ)) (-1)).burgers x = true at h2
    rw [hu, fvd_R_shieldOK_append_stack, Bool.and_eq_true] at h2
    exact h2.1
  have hsbC : sb.count .C ≤ fvd_cf x := fvd_R_count_C_le_of_shieldOK (by omega) hsbS
  obtain ⟨-, p2, p3, p4, p5, -⟩ := fvd_R_run_prefix (x := x) (s := sb) (by omega) hsbC
  have hrec := fvd_R_record_orders hd1 hn1
  have hF := fvd_R_flex_allC hrec
  have hNC : GMS.FK2.NC W n = sb.count .C := rfl
  refine ⟨hn1, by omega, ?_, ?_, ?_, ?_, by rw [hNC]; exact hsbC⟩
  · rw [hos, fvd_R_hf_append hF, fvd_R_count_H_allC hrec, p2, hsbH, zero_add]
  · rw [hos, fvd_R_cf_append hF, p3]
    simp only [GMS.FK2.LH, GMS.XA.cB, GMS.XA.cO]
    change (((window W (-(n : ℤ)) (-1)).orders.count (.ord .C) + (fvd_cf x - sb.count .C) : ℕ) : ℤ) =
      (fvd_cf x : ℤ) - ((sb.count .C : ℤ) - ((window W (-(n : ℤ)) (-1)).orders.count (.ord .C) : ℤ))
    push_cast [hsbC]; ring
  · rw [hos, List.count_append, fvd_R_count_H_allC hrec, p4, hsbH, zero_add]
  · rw [hos, List.count_append, p5, hNC]; omega

/-- `T_{m+d} = T_m + J_d^H(θ^{-T_m}X)`. -/
lemma fvd_R_T_add {a H m d : ℕ} {X : Seq} (hπ : fvd_R_pi a H X < Jtime X)
    (hmd : m + d < fvd_o (fvd_R_obs X (fvd_R_pi a H X))) (hd1 : 1 ≤ d) :
    fvd_R_T a H (m + d) X =
      fvd_R_T a H m X + GMS.FK2.JH (shiftBy (-(fvd_R_T a H m X : ℤ)) X) d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp [fvd_R_T, show d ≠ 0 by omega]
  have hm0 : m ≠ 0 := by omega
  obtain ⟨k1, -⟩ := fvd_R_T_props (m := m) hπ (by omega)
  obtain ⟨k1', -⟩ := fvd_R_T_props (m := m + d) hπ hmd
  rcases k1 with h | k1; · omega
  rcases k1' with h | k1'; · omega
  have hT : fvd_R_T a H m X = fvd_R_pi a H X +
      GMS.FK2.JH (shiftBy (-(fvd_R_pi a H X : ℤ)) X) m := by simp only [fvd_R_T, if_neg hm0]
  have hTd : fvd_R_T a H (m + d) X = fvd_R_pi a H X +
      GMS.FK2.JH (shiftBy (-(fvd_R_pi a H X : ℤ)) X) (m + d) := by
    simp only [fvd_R_T, if_neg (show m + d ≠ 0 by omega)]
  set π := fvd_R_pi a H X
  set V := shiftBy (-(π : ℤ)) X
  set n₁ := GMS.FK2.JH V m
  rw [hT, hTd]
  have hW : shiftBy (-((π + n₁ : ℕ) : ℤ)) X = shiftBy (-(n₁ : ℤ)) V := by
    rw [fvd_R_shift_shift]; congr 1; push_cast; ring
  rw [hW]
  set W := shiftBy (-(n₁ : ℤ)) V
  have hrec := fvd_R_record_orders hm1 k1
  have hNH : ∀ i, n₁ ≤ i → GMS.FK2.NH V i = GMS.FK2.NH W (i - n₁) + m := by
    intro i hi
    rw [fvd_R_NH_eq, fvd_R_bsplit V hi, List.count_append, fvd_R_run_countH (y := fvd_R_obs V n₁) hrec,
      ← fvd_R_NH_eq V n₁, fvd_R_JH_spec' k1]
    rfl
  have hlt := fvd_R_JH_strictMono hm1 (show m < m + d by omega) k1'
  set N := GMS.FK2.JH V (m + d)
  have hN := hNH N hlt.le
  rw [fvd_R_JH_spec' k1'] at hN
  obtain ⟨hW1, hWle⟩ := fvd_R_JH_le_of_le hd1 (show d ≤ GMS.FK2.NH W (N - n₁) by omega)
  have h2 := hNH (n₁ + GMS.FK2.JH W d) (by omega)
  rw [Nat.add_sub_cancel_left, fvd_R_JH_spec' hW1] at h2
  have := (fvd_R_JH_le_of_le (show 1 ≤ m + d by omega) (j := n₁ + GMS.FK2.JH W d) (show m + d ≤ GMS.FK2.NH V (n₁ + GMS.FK2.JH W d) by omega)).2
  omega

/-! ## `L_d` as an event of the unread word -/

lemma fvd_R_LH_negDep (d : ℕ) (u : ℤ) : fvd_R_NegDep {W | ¬ GMS.FK2.LH W d ≤ u} := by
  intro X X' h
  have hJ := fvd_R_JH_congr_neg h d
  have hw : window X (-(GMS.FK2.JH X d : ℤ)) (-1) = window X' (-(GMS.FK2.JH X' d : ℤ)) (-1) := by
    rw [hJ]; exact fvd_R_window_congr fun i hi => h i (by simp only [Finset.mem_Icc] at hi; omega)
  simp only [Set.mem_ofPred_eq, GMS.FK2.LH, hw]

lemma fvd_R_LH_meas (d : ℕ) (u : ℤ) : MeasurableSet {W : Seq | ¬ GMS.FK2.LH W d ≤ u} :=
  (GMS.FK2.measurable_LH d (measurableSet_Iic (a := u))).compl

/-- **One trial** (l.2860-2875): from Lemma `shield-tilt`, eq. `rw-gap` and eq. `rw-race`,
`P[L_d > c_f(x) - ⌈ηd⌉, F_{o(x)}(x)] ≤ q P[F_{o(x)}(x)]` for `h₀ ≤ d ≤ h_f(x)`, `d ≥ 1`. -/
lemma fvd_R_trial (p : unitInterval) (hT : fvd_TiltStatement p) (hR : fvd_RaceBound p)
    {q η : ℝ} {h₀ : ℕ}
    (hG : ∀ h c : ℕ, h₀ ≤ h → 1 ≤ c →
      (mu p (fvd_raceW h c ∩ {X | (fvd_OW X h : ℝ) < η * h})).toReal ≤
        q * (mu p (fvd_raceW h c)).toReal)
    {x : List Demand} {d : ℕ} (hd1 : 1 ≤ d) (hd0 : h₀ ≤ d) (hd : d ≤ fvd_hf x) :
    mu p ({W | ¬ GMS.FK2.LH W d ≤ (fvd_cf x : ℤ) - ⌈η * d⌉₊} ∩ fvd_R_FF x) ≤
      ENNReal.ofReal q * mu p (fvd_R_FF x) := by
  set u : ℤ := (fvd_cf x : ℤ) - ⌈η * d⌉₊
  set A := fvd_raceW d (fvd_cf x + 1)
  set U := {W : Seq | GMS.FK2.LH W d ≤ u}
  set F := fvd_R_FF x
  have hU : MeasurableSet U := GMS.FK2.measurable_LH d (measurableSet_Iic (a := u))
  have hsub : A ⊆ (U ∩ A) ∪ (A ∩ {X | (fvd_OW X d : ℝ) < η * d}) := by
    intro W hWA
    by_cases hO : (fvd_OW W d : ℝ) < η * d
    · exact Or.inr ⟨hWA, hO⟩
    left; refine ⟨?_, hWA⟩
    push Not at hO
    have hc : ⌈η * d⌉₊ ≤ fvd_OW W d := Nat.ceil_le.2 hO
    obtain ⟨h1, h2, h3⟩ := hWA
    have hNC := fvd_R_NC_lt_of_lt_JC (by omega) h2 h3
    change GMS.FK2.LH W d ≤ u
    simp only [GMS.FK2.LH, u]
    simp only [fvd_OW] at hc
    rw [fvd_R_NC_eq] at hNC
    simp only [GMS.XA.cB] at ⊢
    omega
  have hA1 : (mu p A).toReal ≤ (mu p (U ∩ A)).toReal + q * (mu p A).toReal := by
    have h1 : mu p A ≤ mu p (U ∩ A) + mu p (A ∩ {X | (fvd_OW X d : ℝ) < η * d}) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
    linarith [hG d (fvd_cf x + 1) hd0 (by omega)]
  have hApos : 0 < (mu p A).toReal := by
    obtain ⟨c₁, C₁, hc₁, -, hb⟩ := hR
    have := (hb d (fvd_cf x + 1) hd1 (by omega)).1
    have : 0 < c₁ * min 1 (((fvd_cf x + 1 : ℕ) : ℝ) / d) := by
      apply mul_pos hc₁; apply lt_min one_pos; positivity
    linarith
  have htilt := hT x d (fvd_o x) hd1 hd (by have := fvd_R_hf_le_count x; unfold fvd_o; omega) u
  change (mu p (U ∩ A)).toReal * (mu p F).toReal ≤ (mu p (U ∩ F)).toReal * (mu p A).toReal
    at htilt
  have hF : (1 - q) * (mu p F).toReal ≤ (mu p (U ∩ F)).toReal := by
    have hF0 : 0 ≤ (mu p F).toReal := ENNReal.toReal_nonneg
    have : (1 - q) * (mu p F).toReal * (mu p A).toReal ≤ (mu p (U ∩ F)).toReal * (mu p A).toReal := by
      nlinarith
    exact le_of_mul_le_mul_right this hApos
  have hsplit : (mu p (Uᶜ ∩ F)).toReal + (mu p (U ∩ F)).toReal = (mu p F).toReal := by
    have e := measure_inter_add_diff (μ := mu p) F hU
    rw [Set.diff_eq, Set.inter_comm F Uᶜ, Set.inter_comm F U] at e
    rw [← e, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; ring
  have hfin : (mu p (Uᶜ ∩ F)).toReal ≤ q * (mu p F).toReal := by linarith
  change mu p (Uᶜ ∩ F) ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) (Uᶜ ∩ F)),
    ← ENNReal.ofReal_toReal (measure_ne_top (mu p) F)]
  rcases le_or_gt 0 q with hq | hq
  · rw [← ENNReal.ofReal_mul hq]; exact ENNReal.ofReal_le_ofReal hfin
  · have : (mu p (Uᶜ ∩ F)).toReal ≤ 0 := by
      have := ENNReal.toReal_nonneg (a := mu p F); nlinarith
    rw [ENNReal.ofReal_of_nonpos this]; exact zero_le

end FV
