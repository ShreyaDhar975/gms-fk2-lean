import FV.ShieldRegChain

/-!
# FV §7.2: properties (1)-(3) of `π̃` and the small-buffer containment
-/

open Sheffield MeasureTheory ProbabilityTheory Set
open Sheffield.Proved.VC (shiftBy)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-- `{π < J, X_{-π}⋯X_{-1} = w}`. -/
def fvd_R_G (a H : ℕ) (w : List Sym) : Set Seq :=
  {X | fvd_R_pi a H X < Jtime X ∧ Sheffield.segment X (-(fvd_R_pi a H X : ℤ)) (-1) = w}

lemma fvd_R_piT_eq {a H : ℕ} {b δ : ℝ} {L K : ℕ} {X : Seq} (hπ : fvd_R_pi a H X < Jtime X) :
    fvd_R_piT a H b δ L K X = fvd_R_T a H (fvd_R_mk b L (fvd_R_kstar a H K (fvd_R_mk b L)
      (fvd_R_stop δ L) X)) X := by
  simp only [fvd_R_piT, if_pos hπ, fvd_R_tau]

lemma fvd_R_EK_eq {a H : ℕ} {b : ℝ} {L K : ℕ} (hK : fvd_R_mk b L K < H) :
    fvd_R_EK a H K (fvd_R_mk b L) = {X | fvd_R_pi a H X < Jtime X} := by
  ext X
  simp only [fvd_R_EK, Set.mem_ofPred_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, (fvd_R_mk_lt_o hK h le_rfl).2.1⟩⟩

lemma fvd_R_Regular_congr {E : Set Seq} {τ τ' : Seq → ℕ} (h : fvd_R_Regular E τ)
    (he : ∀ X ∈ E, τ' X = τ X) : fvd_R_Regular E τ' := by
  intro X hX
  rw [he X hX]
  refine ⟨(h X hX).1, fun X' hag hF => ?_⟩
  obtain ⟨h1, h2⟩ := (h X hX).2 X' hag hF
  exact ⟨h1, by rw [he X' h1, h2]⟩

/-- **Proposition `shield-regularize` (3)**: `({π < J}, π̃)` is regular. -/
theorem fvd_R_piT_regular {a H : ℕ} {b δ : ℝ} {L K : ℕ} (hK : fvd_R_mk b L K < H) :
    fvd_R_Regular {X | fvd_R_pi a H X < Jtime X} (fvd_R_piT a H b δ L K) := by
  have h := fvd_R_regular_stop a H K (fvd_R_mk b L) (fvd_R_mk_mono b L) (fvd_R_stop δ L)
  rw [fvd_R_EK_eq hK] at h
  exact fvd_R_Regular_congr h fun X hX => by
    have hX' : fvd_R_pi a H X < Jtime X := hX
    simp only [fvd_R_piT, if_pos hX']

/-- **Proposition `shield-regularize` (1), (2)**. -/
theorem fvd_R_piT_props {a H : ℕ} {b δ : ℝ} {L K : ℕ} (hK : fvd_R_mk b L K < H) (hδ : 0 ≤ δ) {X : Seq}
    (hπ : fvd_R_pi a H X < Jtime X) :
    fvd_R_pi a H X ≤ fvd_R_piT a H b δ L K X ∧ fvd_R_piT a H b δ L K X < Jtime X ∧
      Demand.flex ∉ (window X (-(fvd_R_piT a H b δ L K X : ℤ)) (-(fvd_R_pi a H X : ℤ) - 1)).orders ∧
      fvd_hf (fvd_R_obs X (fvd_R_pi a H X)) ≤
        fvd_hf (fvd_R_obs X (fvd_R_piT a H b δ L K X)) + fvd_R_mk b L K ∧
      (fvd_R_obs X (fvd_R_pi a H X)).count (.ord .H) ≤
        (fvd_R_obs X (fvd_R_piT a H b δ L K X)).count (.ord .H) + fvd_R_mk b L K ∧
      ((fvd_R_obs X (fvd_R_pi a H X)).count (.ord .C) : ℝ) ≤
        (fvd_R_obs X (fvd_R_piT a H b δ L K X)).count (.ord .C) + δ * L := by
  rw [fvd_R_piT_eq hπ]
  generalize hks_def : fvd_R_kstar a H K (fvd_R_mk b L) (fvd_R_stop δ L) X = ks
  have hks : ks ≤ K := hks_def ▸ fvd_R_first_le _ _
  obtain ⟨hmH, hmo, hmhf⟩ := fvd_R_mk_lt_o hK hπ hks
  obtain ⟨-, k2, k3, -⟩ := fvd_R_T_props hπ hmo
  obtain ⟨c1, c2, c3⟩ := fvd_R_T_counts hπ hmhf
  have hmK := fvd_R_mk_mono b L hks
  refine ⟨by simp [fvd_R_T], k2, k3, by omega, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos ks with h0 | hpos
  · rw [h0]
    have : fvd_R_T a H (fvd_R_mk b L 0) X = fvd_R_pi a H X := by simp [fvd_R_T, fvd_R_mk]
    rw [this]
    have : 0 ≤ δ * L := by positivity
    linarith
  · have hn : ¬ fvd_R_stop δ L 0 (fvd_R_obs X (fvd_R_T a H (fvd_R_mk b L 0) X)) := by
      intro hs
      have := (fvd_R_first_spec (K := K)
        (d := fun k => fvd_R_stop δ L k (fvd_R_obs X (fvd_R_T a H (fvd_R_mk b L k) X)))
        (Nat.zero_le _) hs).1
      change fvd_R_kstar a H K (fvd_R_mk b L) (fvd_R_stop δ L) X ≤ 0 at this
      omega
    have e0 : fvd_R_T a H (fvd_R_mk b L 0) X = fvd_R_pi a H X := by simp [fvd_R_T, fvd_R_mk]
    rw [e0] at hn
    simp only [fvd_R_stop, pow_zero, div_one, not_le] at hn
    have : ((fvd_R_obs X (fvd_R_pi a H X)).count (.ord .C) : ℝ) ≤
        (fvd_R_obs X (fvd_R_T a H (fvd_R_mk b L ks) X)).count (.ord .C) +
          (fvd_cf (fvd_R_obs X (fvd_R_pi a H X)) : ℝ) := by exact_mod_cast c3
    linarith

/-- **Small final buffer forces all early trials to fail.** -/
lemma fvd_R_small_sub {a H : ℕ} {b δ : ℝ} {L K : ℕ} (hδ : 0 < δ) (hL : 1 ≤ L) (w : List Sym)
    {ζ : ℝ} {k : ℕ} (hk : k ≤ K) (hζ : ζ < δ / 2 ^ k) :
    {X | X ∈ fvd_R_G a H w ∧ (fvd_cf (fvd_R_obs X (fvd_R_piT a H b δ L K X)) : ℝ) ≤ ζ * L} ⊆
      fvd_R_Dk a H b δ L w k := by
  rintro X ⟨⟨hπ, hseg⟩, hc⟩
  refine ⟨hπ, hseg, fun i hi hs => ?_⟩
  obtain ⟨h1, h2⟩ := fvd_R_first_spec (K := K)
    (d := fun k => fvd_R_stop δ L k (fvd_R_obs X (fvd_R_T a H (fvd_R_mk b L k) X)))
    (show i ≤ K by omega) hs
  rw [fvd_R_piT_eq hπ] at hc
  have h2' : δ * L / 2 ^ (fvd_R_kstar a H K (fvd_R_mk b L) (fvd_R_stop δ L) X) ≤
      fvd_cf (fvd_R_obs X (fvd_R_T a H (fvd_R_mk b L
        (fvd_R_kstar a H K (fvd_R_mk b L) (fvd_R_stop δ L) X)) X)) := h2
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hpow : (2 : ℝ) ^ (fvd_R_kstar a H K (fvd_R_mk b L) (fvd_R_stop δ L) X) ≤ 2 ^ k :=
    pow_le_pow_right₀ (by norm_num) (h1.trans hi)
  have h3 : δ * L / 2 ^ k ≤ δ * L / 2 ^ (fvd_R_kstar a H K (fvd_R_mk b L) (fvd_R_stop δ L) X) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have h4 : ζ * L < δ * L / 2 ^ k := by
    rw [mul_div_right_comm]; exact mul_lt_mul_of_pos_right hζ hLp
  linarith

end FV
