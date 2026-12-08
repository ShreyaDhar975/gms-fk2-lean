import FV.ShieldRegStep

/-!
# FV §7.2: the regularized time `π̃` and the chain of trials (Proposition `shield-regularize`)

`d_k = ⌊bL2^{-k}⌋`, `m_k = d_1 + ⋯ + d_k`; at `T_{m_k}` stop at the first `k ≤ K` with
`c_f(X(-T_{m_k},-1)) ≥ δ2^{-k}L`, else at `K`; `π̃ = T_{m_{k*}}` on `{π < J}`, `π̃ = J` otherwise.
-/

open Sheffield MeasureTheory ProbabilityTheory Set
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-- `d_k = ⌊b L 2^{-k}⌋`. -/
def fvd_R_dk (b : ℝ) (L k : ℕ) : ℕ := ⌊b * L / 2 ^ k⌋₊

/-- `m_k = ∑_{i=1}^k d_i`. -/
def fvd_R_mk (b : ℝ) (L k : ℕ) : ℕ := ∑ i ∈ Finset.range k, fvd_R_dk b L (i + 1)

/-- The stopping rule: `c_f(x) ≥ δ 2^{-k} L`. -/
def fvd_R_stop (δ : ℝ) (L k : ℕ) (x : List Demand) : Prop := δ * L / 2 ^ k ≤ fvd_cf x

/-- **The regularized time `π̃`** (Proposition `shield-regularize`). -/
def fvd_R_piT (a H : ℕ) (b δ : ℝ) (L K : ℕ) (X : Seq) : ℕ :=
  if fvd_R_pi a H X < Jtime X then fvd_R_tau a H K (fvd_R_mk b L) (fvd_R_stop δ L) X
  else Jtime X

lemma fvd_R_mk_succ (b : ℝ) (L k : ℕ) :
    fvd_R_mk b L (k + 1) = fvd_R_mk b L k + fvd_R_dk b L (k + 1) := by
  simp [fvd_R_mk, Finset.sum_range_succ]

lemma fvd_R_mk_mono (b : ℝ) (L : ℕ) : Monotone (fvd_R_mk b L) := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | step _ ih => rw [fvd_R_mk_succ]; omega

/-- The numerical requirements on the parameters (l.2829-2836). -/
def fvd_R_Good (H : ℕ) (b δ η : ℝ) (h₀ L K : ℕ) : Prop :=
  fvd_R_mk b L K < H ∧ ∀ k, 1 ≤ k → k ≤ K →
    1 ≤ fvd_R_dk b L k ∧ h₀ ≤ fvd_R_dk b L k ∧ δ * L / 2 ^ k ≤ η * fvd_R_dk b L k

lemma fvd_R_hf_lt_o (x : List Demand) : fvd_hf x < fvd_o x := by
  have := fvd_R_hf_le_count x; unfold fvd_o; omega

/-- Order counts at `T_m`, `m ≤ h_f(X(-π,-1))`. -/
lemma fvd_R_T_counts {a H m : ℕ} {X : Seq} (hπ : fvd_R_pi a H X < Jtime X)
    (hm : m ≤ fvd_hf (fvd_R_obs X (fvd_R_pi a H X))) :
    fvd_hf (fvd_R_obs X (fvd_R_T a H m X)) = fvd_hf (fvd_R_obs X (fvd_R_pi a H X)) - m ∧
      (fvd_R_obs X (fvd_R_T a H m X)).count (.ord .H) =
        (fvd_R_obs X (fvd_R_pi a H X)).count (.ord .H) - m ∧
      (fvd_R_obs X (fvd_R_pi a H X)).count (.ord .C) ≤
        (fvd_R_obs X (fvd_R_T a H m X)).count (.ord .C) + fvd_cf (fvd_R_obs X (fvd_R_pi a H X)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp [fvd_R_T]
  have hm0 : m ≠ 0 := by omega
  obtain ⟨⟨-, -, hS⟩, -⟩ := fvd_R_pi_spec hπ
  obtain ⟨-, -, e1, -, e3, e4, e5⟩ := fvd_R_adv hπ hS hm1 hm
  have hT : fvd_R_T a H m X = fvd_R_pi a H X +
      GMS.FK2.JH (shiftBy (-(fvd_R_pi a H X : ℤ)) X) m := by simp only [fvd_R_T, if_neg hm0]
  rw [hT]
  exact ⟨e1, e3, by omega⟩

/-- The chain events: `π < J`, the word at `π` is `w`, and trials `0, …, k` fail. -/
def fvd_R_Dk (a H : ℕ) (b δ : ℝ) (L : ℕ) (w : List Sym) (k : ℕ) : Set Seq :=
  {X | fvd_R_pi a H X < Jtime X ∧ Sheffield.segment X (-(fvd_R_pi a H X : ℤ)) (-1) = w ∧
    ∀ i ≤ k, ¬ fvd_R_stop δ L i (fvd_R_obs X (fvd_R_T a H (fvd_R_mk b L i) X))}

lemma fvd_R_mk_lt_o {a H : ℕ} {b : ℝ} {L K : ℕ} (hK : fvd_R_mk b L K < H) {X : Seq}
    (hπ : fvd_R_pi a H X < Jtime X) {i : ℕ} (hi : i ≤ K) :
    fvd_R_mk b L i < H ∧ fvd_R_mk b L i < fvd_o (fvd_R_obs X (fvd_R_pi a H X)) ∧
      fvd_R_mk b L i ≤ fvd_hf (fvd_R_obs X (fvd_R_pi a H X)) := by
  obtain ⟨⟨-, hH, -⟩, -⟩ := fvd_R_pi_spec hπ
  have := fvd_R_mk_mono b L hi
  have := fvd_R_hf_lt_o (fvd_R_obs X (fvd_R_pi a H X))
  omega

/-- **One link of the chain**: `μ(D_{j+1}) ≤ q μ(D_j)`. -/
theorem fvd_R_chain_step (p : unitInterval) (hT : fvd_TiltStatement p) (hR : fvd_RaceBound p)
    {q η : ℝ} {h₀ : ℕ}
    (hG : ∀ h c : ℕ, h₀ ≤ h → 1 ≤ c →
      (mu p (fvd_raceW h c ∩ {X | (fvd_OW X h : ℝ) < η * h})).toReal ≤
        q * (mu p (fvd_raceW h c)).toReal)
    {a H : ℕ} {b δ : ℝ} {L K : ℕ} (hgood : fvd_R_Good H b δ η h₀ L K) (w : List Sym)
    {j : ℕ} (hj : j + 1 ≤ K) :
    mu p (fvd_R_Dk a H b δ L w (j + 1)) ≤ ENNReal.ofReal q * mu p (fvd_R_Dk a H b δ L w j) := by
  obtain ⟨hK, hd⟩ := hgood
  obtain ⟨hd1, hd0, hdη⟩ := hd (j + 1) (by omega) hj
  set m := fvd_R_mk b L j
  set d := fvd_R_dk b L (j + 1)
  have hmd : fvd_R_mk b L (j + 1) = m + d := fvd_R_mk_succ b L j
  set E := fvd_R_Tlt a H m
  set τ := fvd_R_T a H m
  have hE : fvd_R_Regular E τ := fvd_R_regular_T a H m
  set D := fvd_R_Dk a H b δ L w j
  have hDE : D ⊆ E := by
    rintro X ⟨hπ, -, -⟩
    show X ∈ fvd_R_Tlt a H m
    rw [fvd_R_Tlt_eq]; exact ⟨hπ, (fvd_R_mk_lt_o hK hπ (by omega)).2.1⟩
  have hDet : fvd_R_Determined E D τ := by
    refine ⟨hDE, fun X ⟨hπ, hseg, hfail⟩ X' hX' hτ hag => ?_⟩
    set t := τ X
    have hag' : ∀ i ∈ Finset.Icc (-(t : ℤ)) (-1), X i = X' i := fun i hi => (hag i hi).symm
    obtain ⟨hπ', -, hT'⟩ := hX'
    have hm := (fvd_R_mk_lt_o hK hπ (i := j) (by omega)).2.1
    obtain ⟨-, htJ, -⟩ := fvd_R_T_props hπ hm
    have hπt : fvd_R_pi a H X ≤ t := by simp [t, τ, fvd_R_T]
    have hπt' : fvd_R_pi a H X' ≤ t := by rw [← hτ]; simp [τ, fvd_R_T]
    have hπeq : fvd_R_pi a H X' = fvd_R_pi a H X :=
      (fvd_R_pi_eq_of_agree hπt htJ hπt' (by rw [← hτ]; exact hT') hag').symm
    refine ⟨by rw [hπeq]; omega, ?_, fun i hi => ?_⟩
    · rw [hπeq, ← hseg]
      exact (fvd_R_segment_eq_iff _).2 (fvd_R_agree_sub hag (by omega) le_rfl)
    · have hmi := (fvd_R_mk_lt_o hK hπ (i := i) (by omega)).2.1
      obtain ⟨e1, -⟩ := fvd_R_T_props hπ hmi
      have hle : fvd_R_T a H (fvd_R_mk b L i) X ≤ t :=
        fvd_R_T_mono hπ hm (fvd_R_mk_mono b L hi)
      have hTi := fvd_R_T_congr hπeq e1 hle hag'
      have hobs : fvd_R_obs X' (fvd_R_T a H (fvd_R_mk b L i) X') =
          fvd_R_obs X (fvd_R_T a H (fvd_R_mk b L i) X) := by
        rw [hTi]; unfold fvd_R_obs
        rw [fvd_R_window_congr (fvd_R_agree_sub hag (by omega) le_rfl)]
      rw [hobs]; exact hfail i hi
  set B : List Demand → Set Seq := fun x => {W | ¬ GMS.FK2.LH W d ≤ (fvd_cf x : ℤ) - ⌈η * d⌉₊}
  -- `d ≤ h_f` of the observed word at `τ`
  have hdhf : ∀ X ∈ D, d ≤ fvd_hf (fvd_R_obs X (τ X)) := by
    rintro X ⟨hπ, -, -⟩
    obtain ⟨hlt, -, hle⟩ := fvd_R_mk_lt_o hK hπ (i := j + 1) hj
    obtain ⟨-, hH, -⟩ := (fvd_R_pi_spec hπ).1
    rw [(fvd_R_T_counts hπ (m := m) (by have := fvd_R_mk_mono b L (Nat.le_succ j); omega)).1]
    omega
  have hsub : fvd_R_Dk a H b δ L w (j + 1) ⊆
      {X | X ∈ D ∧ shiftBy (-(τ X : ℤ)) X ∈ B (fvd_R_obs X (τ X))} := by
    rintro X ⟨hπ, hseg, hfail⟩
    have hXD : X ∈ D := ⟨hπ, hseg, fun i hi => hfail i (by omega)⟩
    refine ⟨hXD, ?_⟩
    have hm := (fvd_R_mk_lt_o hK hπ (i := j) (by omega)).2.1
    have hmd' := (fvd_R_mk_lt_o hK hπ (i := j + 1) hj).2.1
    rw [hmd] at hmd'
    obtain ⟨-, htJ, -, hS, -⟩ := fvd_R_T_props hπ hm
    obtain ⟨-, -, -, hcf, -⟩ := fvd_R_adv htJ hS hd1 (hdhf X hXD)
    have hadd := fvd_R_T_add hπ hmd' hd1
    have hf := hfail (j + 1) le_rfl
    rw [hmd, hadd] at hf
    intro hLH
    apply hf
    unfold fvd_R_stop
    have h1 : (⌈η * d⌉₊ : ℤ) ≤ (fvd_cf (fvd_R_obs X (fvd_R_T a H m X +
        GMS.FK2.JH (shiftBy (-(fvd_R_T a H m X : ℤ)) X) d)) : ℤ) := by
      have hLH' : GMS.FK2.LH (shiftBy (-(fvd_R_T a H (fvd_R_mk b L j) X : ℤ)) X) d ≤
          (fvd_cf (fvd_R_obs X (fvd_R_T a H (fvd_R_mk b L j) X)) : ℤ) - ⌈η * d⌉₊ := hLH
      rw [hcf]
      omega
    have h2 : (⌈η * d⌉₊ : ℝ) ≤ (fvd_cf (fvd_R_obs X (fvd_R_T a H m X +
        GMS.FK2.JH (shiftBy (-(fvd_R_T a H m X : ℤ)) X) d)) : ℝ) := by exact_mod_cast h1
    exact hdη.trans ((Nat.le_ceil _).trans h2)
  calc mu p (fvd_R_Dk a H b δ L w (j + 1))
      ≤ mu p {X | X ∈ D ∧ shiftBy (-(τ X : ℤ)) X ∈ B (fvd_R_obs X (τ X))} := measure_mono hsub
    _ ≤ ENNReal.ofReal q * mu p D :=
        fvd_R_step_bound p hE hDet B (fun x => fvd_R_LH_meas d _) (fun x => fvd_R_LH_negDep d _) _
          (fun X _ => fvd_R_FF_pos p hR _)
          (fun X hX => fvd_R_trial p hT hR hG hd1 hd0 (hdhf X hX))

/-- Iterating: `μ(D_k) ≤ q^k μ{π < J, X_{-π}⋯X_{-1} = w}` for `k ≤ K`. -/
theorem fvd_R_chain (p : unitInterval) (hT : fvd_TiltStatement p) (hR : fvd_RaceBound p)
    {q η : ℝ} {h₀ : ℕ}
    (hG : ∀ h c : ℕ, h₀ ≤ h → 1 ≤ c →
      (mu p (fvd_raceW h c ∩ {X | (fvd_OW X h : ℝ) < η * h})).toReal ≤
        q * (mu p (fvd_raceW h c)).toReal)
    {a H : ℕ} {b δ : ℝ} {L K : ℕ} (hgood : fvd_R_Good H b δ η h₀ L K) (w : List Sym) :
    ∀ k ≤ K, mu p (fvd_R_Dk a H b δ L w k) ≤ ENNReal.ofReal q ^ k *
      mu p {X | fvd_R_pi a H X < Jtime X ∧ Sheffield.segment X (-(fvd_R_pi a H X : ℤ)) (-1) = w} := by
  intro k hk
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact measure_mono fun X ⟨h1, h2, _⟩ => ⟨h1, h2⟩
  | succ k ih =>
    calc mu p (fvd_R_Dk a H b δ L w (k + 1)) ≤ ENNReal.ofReal q * mu p (fvd_R_Dk a H b δ L w k) :=
          fvd_R_chain_step p hT hR hG hgood w hk
      _ ≤ ENNReal.ofReal q * (ENNReal.ofReal q ^ k * _) := by gcongr; exact ih (by omega)
      _ = _ := by ring

end FV
