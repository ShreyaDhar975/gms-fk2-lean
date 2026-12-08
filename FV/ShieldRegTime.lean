import FV.ShieldRegPi

/-!
# FV §7.1: `π`, the recognition property, relative record times, the conditional law

Fixed `a ≥ 1` (any `a`) and `H ≥ 1`; `J = Jtime`.
* `fvd_R_pi a H X` (`π`): the least `j < J` with `j ≥ a`, `h_f(X(-j,-1)) ≥ H`, and every
  cheeseburger of `X(-J,-j-1)` matched to a typed cheeseburger order of `X(-j,-1)`; `π = J` if none.
* `fvd_R_recognition`: if `π ≤ j < J`, `π` is the least `k ∈ [a,j]` with the buffer and with
  every cheeseburger of `X(-j,-k-1)` matched to a typed cheeseburger order of `X(-k,-1)`.
* `fvd_R_T a H m X` (`T_m`): `π + J_m^H(θ^{-π}X)`, i.e. the first `j ≥ π` such that `X(-j,-π-1)`
  contains `m` hamburgers (`T_0 = π`).
* `fvd_R_regular_stop`: the stopping-index version of the conditional-law property (l.2799);
  `fvd_R_regular_T`: the fixed-`m` version on `{T_m < J}`.
-/

open Sheffield MeasureTheory ProbabilityTheory Set
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-- The defining condition of `π` at `j` (with the true `J`). -/
def fvd_R_cond (a H : ℕ) (X : Seq) (j : ℕ) : Prop :=
  a ≤ j ∧ H ≤ fvd_hf (fvd_R_obs X j) ∧
    fvd_shieldOK (window X (-(Jtime X : ℤ)) (-(j : ℤ) - 1)).burgers (fvd_R_obs X j) = true

/-- `π` (l.2753): least `j < J` satisfying `fvd_R_cond`, `π = J` if there is none. -/
def fvd_R_pi (a H : ℕ) (X : Seq) : ℕ :=
  if h : ∃ j, j < Jtime X ∧ fvd_R_cond a H X j then Nat.find h else Jtime X

/-- The finite-word condition of the recognition property. -/
def fvd_R_condFin (a H : ℕ) (X : Seq) (j k : ℕ) : Prop :=
  a ≤ k ∧ H ≤ fvd_hf (fvd_R_obs X k) ∧
    fvd_shieldOK (window X (-(j : ℤ)) (-(k : ℤ) - 1)).burgers (fvd_R_obs X k) = true

lemma fvd_R_pi_spec {a H : ℕ} {X : Seq} (h : fvd_R_pi a H X < Jtime X) :
    fvd_R_cond a H X (fvd_R_pi a H X) ∧
      ∀ k < fvd_R_pi a H X, ¬ (k < Jtime X ∧ fvd_R_cond a H X k) := by
  have hex : ∃ j, j < Jtime X ∧ fvd_R_cond a H X j := by
    by_contra hc; unfold fvd_R_pi at h; rw [dif_neg hc] at h; omega
  have e : fvd_R_pi a H X = Nat.find hex := by unfold fvd_R_pi; rw [dif_pos hex]
  rw [e]
  exact ⟨(Nat.find_spec hex).2, fun k hk => Nat.find_min hex hk⟩

lemma fvd_R_pi_le_of {a H : ℕ} {X : Seq} {j : ℕ} (hj : j < Jtime X) (hc : fvd_R_cond a H X j) :
    fvd_R_pi a H X ≤ j := by
  have hex : ∃ j, j < Jtime X ∧ fvd_R_cond a H X j := ⟨j, hj, hc⟩
  unfold fvd_R_pi; rw [dif_pos hex]; exact Nat.find_min' hex ⟨hj, hc⟩

/-- **The recognition property** (l.2763). -/
theorem fvd_R_recognition {a H : ℕ} {X : Seq} (hπ : fvd_R_pi a H X < Jtime X) {j : ℕ}
    (hj1 : fvd_R_pi a H X ≤ j) (hj2 : j < Jtime X) :
    fvd_R_condFin a H X j (fvd_R_pi a H X) ∧
      ∀ k < fvd_R_pi a H X, ¬ fvd_R_condFin a H X j k := by
  obtain ⟨⟨ha, hH, hS⟩, hmin⟩ := fvd_R_pi_spec hπ
  refine ⟨⟨ha, hH, fvd_R_shield_mono X hj1 hj2.le hS⟩, fun k hk ⟨hka, hkH, hkS⟩ => ?_⟩
  apply hmin k hk ⟨by omega, hka, hkH, ?_⟩
  rw [fvd_R_shield_reduce X hk.le hπ.le hS]
  exact fvd_R_shield_mono X hk.le hj1 hkS

lemma fvd_R_agree_sub {X X' : Seq} {j : ℕ} (h : ∀ i ∈ Finset.Icc (-(j : ℤ)) (-1), X i = X' i)
    {a b : ℤ} (ha : -(j : ℤ) ≤ a) (hb : b ≤ -1) : ∀ i ∈ Finset.Icc a b, X i = X' i := by
  intro i hi; simp only [Finset.mem_Icc] at hi
  exact h i (by simp only [Finset.mem_Icc]; omega)

lemma fvd_R_condFin_congr {a H : ℕ} {X X' : Seq} {j k : ℕ} (hk : k ≤ j)
    (h : ∀ i ∈ Finset.Icc (-(j : ℤ)) (-1), X i = X' i) :
    fvd_R_condFin a H X j k ↔ fvd_R_condFin a H X' j k := by
  have h1 : fvd_R_obs X k = fvd_R_obs X' k := by
    unfold fvd_R_obs; rw [fvd_R_window_congr (fvd_R_agree_sub h (by omega) le_rfl)]
  have h2 : window X (-(j : ℤ)) (-(k : ℤ) - 1) = window X' (-(j : ℤ)) (-(k : ℤ) - 1) :=
    fvd_R_window_congr (fvd_R_agree_sub h le_rfl (by omega))
  simp only [fvd_R_condFin, h1, h2]

/-- `π` is determined by `X_{-j} ⋯ X_{-1}` on `{π ≤ j < J}`. -/
theorem fvd_R_pi_eq_of_agree {a H : ℕ} {X X' : Seq} {j : ℕ}
    (h1 : fvd_R_pi a H X ≤ j) (h2 : j < Jtime X) (h1' : fvd_R_pi a H X' ≤ j) (h2' : j < Jtime X')
    (h : ∀ i ∈ Finset.Icc (-(j : ℤ)) (-1), X i = X' i) : fvd_R_pi a H X = fvd_R_pi a H X' := by
  obtain ⟨hP, hmin⟩ := fvd_R_recognition (by omega) h1 h2
  obtain ⟨hP', hmin'⟩ := fvd_R_recognition (by omega) h1' h2'
  have h' : ∀ i ∈ Finset.Icc (-(j : ℤ)) (-1), X' i = X i := fun i hi => (h i hi).symm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hmin' _ hlt ((fvd_R_condFin_congr h1 h).1 hP)
  · exact hmin _ hlt ((fvd_R_condFin_congr h1' h').1 hP')

/-! ## Relative hamburger-record times -/

/-- `T_m = π + J_m^H(θ^{-π}X)` (`T_0 = π`; junk value `π` if `J_m^H(θ^{-π}X)` does not exist). -/
def fvd_R_T (a H m : ℕ) (X : Seq) : ℕ :=
  fvd_R_pi a H X + if m = 0 then 0 else GMS.FK2.JH (shiftBy (-(fvd_R_pi a H X : ℤ)) X) m

/-- `{T_m < J}` (with `π < J` and `T_m` existing). -/
def fvd_R_Tlt (a H m : ℕ) : Set Seq :=
  {X | fvd_R_pi a H X < Jtime X ∧
    (m = 0 ∨ 1 ≤ GMS.FK2.JH (shiftBy (-(fvd_R_pi a H X : ℤ)) X) m) ∧ fvd_R_T a H m X < Jtime X}

lemma fvd_R_window_empty' (X : Seq) (t : ℕ) : window X (-(t : ℤ)) (-(t : ℤ) - 1) = Reduced.empty :=
  Sheffield.Proved.IS.window_empty X (by omega)

lemma fvd_R_T_props {a H m : ℕ} {X : Seq} (hπ : fvd_R_pi a H X < Jtime X)
    (hm : m < fvd_o (fvd_R_obs X (fvd_R_pi a H X))) :
    (m = 0 ∨ 1 ≤ GMS.FK2.JH (shiftBy (-(fvd_R_pi a H X : ℤ)) X) m) ∧
      fvd_R_T a H m X < Jtime X ∧
      Demand.flex ∉ (window X (-(fvd_R_T a H m X : ℤ)) (-(fvd_R_pi a H X : ℤ) - 1)).orders ∧
      fvd_shieldOK (window X (-(Jtime X : ℤ)) (-(fvd_R_T a H m X : ℤ) - 1)).burgers
        (fvd_R_obs X (fvd_R_T a H m X)) = true ∧
      GMS.FK2.JH (shiftBy (-(fvd_R_pi a H X : ℤ)) X) (fvd_o (fvd_R_obs X (fvd_R_pi a H X))) =
        Jtime X - fvd_R_pi a H X := by
  set π := fvd_R_pi a H X
  set V := shiftBy (-(π : ℤ)) X
  obtain ⟨⟨-, -, hS⟩, -⟩ := fvd_R_pi_spec hπ
  obtain ⟨hJo, -⟩ := fvd_R_fwd hπ hS
  have hJo1 : 1 ≤ GMS.FK2.JH V (fvd_o (fvd_R_obs X π)) := by rw [hJo]; omega
  have key : (m = 0 ∨ 1 ≤ GMS.FK2.JH V m) ∧ fvd_R_T a H m X < Jtime X ∧
      Demand.flex ∉ (window X (-(fvd_R_T a H m X : ℤ)) (-(π : ℤ) - 1)).orders := by
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have hT0 : fvd_R_T a H 0 X = π := by simp [fvd_R_T, π]
      refine ⟨Or.inl rfl, by rw [hT0]; exact hπ, ?_⟩
      rw [hT0, fvd_R_window_empty']; simp [Reduced.empty]
    · have hlt := fvd_R_JH_strictMono hm1 hm hJo1
      have h1 := (fvd_R_JH_mono hm1 hm.le hJo1).1
      have hT : fvd_R_T a H m X = π + GMS.FK2.JH V m := by
        simp [fvd_R_T, π, V, show m ≠ 0 by omega]
      have hJo' : GMS.FK2.JH V (fvd_o (fvd_R_obs X π)) = Jtime X - π := hJo
      refine ⟨Or.inr h1, by rw [hT]; omega, ?_⟩
      rw [hT, ← fvd_R_window_shift' X π (GMS.FK2.JH V m)]
      intro hF
      have := fvd_R_record_orders hm1 h1 _ hF
      cases this
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨k1, k2, k3, ?_, hJo⟩
  have := fvd_R_shield_transfer X (k := π) (k' := fvd_R_T a H m X) (j := Jtime X)
    (by simp [fvd_R_T, π]) k2.le k3
  rw [hS, eq_comm, Bool.and_eq_true] at this
  exact this.2

/-- `{T_m < J} = {π < J, m < o(X(-π,-1))}`. -/
lemma fvd_R_Tlt_eq (a H m : ℕ) :
    fvd_R_Tlt a H m = {X | fvd_R_pi a H X < Jtime X ∧ m < fvd_o (fvd_R_obs X (fvd_R_pi a H X))} := by
  ext X
  simp only [fvd_R_Tlt, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hπ, hex, hT⟩
    refine ⟨hπ, ?_⟩
    by_contra hc; push Not at hc
    obtain ⟨⟨-, -, hS⟩, -⟩ := fvd_R_pi_spec hπ
    obtain ⟨hJo, -⟩ := fvd_R_fwd hπ hS
    have ho := fvd_R_o_pos (fvd_R_obs X (fvd_R_pi a H X))
    rcases hex with h0 | hex
    · omega
    have := (fvd_R_JH_mono ho hc hex).2
    simp only [fvd_R_T, show m ≠ 0 by omega, if_false] at hT
    omega
  · rintro ⟨hπ, hm⟩
    obtain ⟨k1, k2, -⟩ := fvd_R_T_props hπ hm
    exact ⟨hπ, k1, k2⟩

/-! ## Stopping indices -/

/-- First `k ≤ K` with `d k`, else `K`. -/
def fvd_R_first (K : ℕ) (d : ℕ → Prop) : ℕ :=
  if h : ∃ k, k ≤ K ∧ d k then Nat.find h else K

lemma fvd_R_first_le (K : ℕ) (d : ℕ → Prop) : fvd_R_first K d ≤ K := by
  unfold fvd_R_first; split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

lemma fvd_R_first_congr {K : ℕ} {d d' : ℕ → Prop} (h : ∀ k ≤ fvd_R_first K d, (d k ↔ d' k)) :
    fvd_R_first K d' = fvd_R_first K d := by
  by_cases hex : ∃ k, k ≤ K ∧ d k
  · have e : fvd_R_first K d = Nat.find hex := by unfold fvd_R_first; rw [dif_pos hex]
    have hs := Nat.find_spec hex
    have hex' : ∃ k, k ≤ K ∧ d' k := ⟨_, hs.1, (h _ e.ge).1 hs.2⟩
    have e' : fvd_R_first K d' = Nat.find hex' := by unfold fvd_R_first; rw [dif_pos hex']
    rw [e', e, Nat.find_eq_iff]
    refine ⟨⟨hs.1, (h _ e.ge).1 hs.2⟩, fun k hk ⟨hk1, hk2⟩ => ?_⟩
    exact Nat.find_min hex hk ⟨hk1, (h k (by rw [e]; exact hk.le)).2 hk2⟩
  · have e : fvd_R_first K d = K := by unfold fvd_R_first; rw [dif_neg hex]
    have hex' : ¬ ∃ k, k ≤ K ∧ d' k := by
      rintro ⟨k, hk1, hk2⟩; exact hex ⟨k, hk1, (h k (by rw [e]; exact hk1)).2 hk2⟩
    unfold fvd_R_first; rw [dif_neg hex', dif_neg hex]

lemma fvd_R_first_spec {K : ℕ} {d : ℕ → Prop} {i : ℕ} (hi : i ≤ K) (hd : d i) :
    fvd_R_first K d ≤ i ∧ d (fvd_R_first K d) := by
  have hex : ∃ k, k ≤ K ∧ d k := ⟨i, hi, hd⟩
  have e : fvd_R_first K d = Nat.find hex := by unfold fvd_R_first; rw [dif_pos hex]
  rw [e]; exact ⟨Nat.find_min' hex ⟨hi, hd⟩, (Nat.find_spec hex).2⟩

/-- The stopping index: the first `k ≤ K` such that `stop k` holds for the word observed at
`T_{ms k}`, else `K`. -/
def fvd_R_kstar (a H K : ℕ) (ms : ℕ → ℕ) (stop : ℕ → List Demand → Prop) (X : Seq) : ℕ :=
  fvd_R_first K fun k => stop k (fvd_R_obs X (fvd_R_T a H (ms k) X))

/-- The stopped relative record time `T_{ms(k*)}`. -/
def fvd_R_tau (a H K : ℕ) (ms : ℕ → ℕ) (stop : ℕ → List Demand → Prop) (X : Seq) : ℕ :=
  fvd_R_T a H (ms (fvd_R_kstar a H K ms stop X)) X

/-- `{π < J, ms K < o(X(-π,-1))}`: all record times `T_{ms k}`, `k ≤ K`, precede `J`. -/
def fvd_R_EK (a H K : ℕ) (ms : ℕ → ℕ) : Set Seq :=
  {X | fvd_R_pi a H X < Jtime X ∧ ms K < fvd_o (fvd_R_obs X (fvd_R_pi a H X))}

lemma fvd_R_T_mono {a H : ℕ} {X : Seq} {m m' : ℕ} (hπ : fvd_R_pi a H X < Jtime X)
    (hm' : m' < fvd_o (fvd_R_obs X (fvd_R_pi a H X))) (hmm : m ≤ m') :
    fvd_R_T a H m X ≤ fvd_R_T a H m' X := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp [fvd_R_T]
  · obtain ⟨k1, -⟩ := fvd_R_T_props hπ hm'
    rcases k1 with h0 | k1
    · omega
    have := (fvd_R_JH_mono hm1 hmm k1).2
    simp only [fvd_R_T, show m ≠ 0 by omega, show m' ≠ 0 by omega, if_false]; omega

/-- Congruence of `T_m` for words agreeing on `[-t,-1]`, `T_m X ≤ t`, with the same `π`. -/
lemma fvd_R_T_congr {a H : ℕ} {X X' : Seq} {m t : ℕ} (hπ : fvd_R_pi a H X' = fvd_R_pi a H X)
    (hex : m = 0 ∨ 1 ≤ GMS.FK2.JH (shiftBy (-(fvd_R_pi a H X : ℤ)) X) m)
    (hT : fvd_R_T a H m X ≤ t) (h : ∀ i ∈ Finset.Icc (-(t : ℤ)) (-1), X i = X' i) :
    fvd_R_T a H m X' = fvd_R_T a H m X := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp [fvd_R_T, hπ]
  rcases hex with h0 | hex
  · omega
  have hm0 : m ≠ 0 := by omega
  simp only [fvd_R_T, if_neg hm0, hπ] at hT ⊢
  congr 1
  apply fvd_R_JH_congr hex rfl
  intro i hi
  simp only [Finset.mem_Icc] at hi
  simp only [shiftBy]
  exact h _ (by simp only [Finset.mem_Icc]; omega)

/-- **The conditional-law property at a stopping index among relative hamburger-record times**
(l.2775-2803): the pair `(E_K, τ)` is regular. -/
theorem fvd_R_regular_stop (a H K : ℕ) (ms : ℕ → ℕ) (hms : Monotone ms)
    (stop : ℕ → List Demand → Prop) :
    fvd_R_Regular (fvd_R_EK a H K ms) (fvd_R_tau a H K ms stop) := by
  intro X ⟨hπ, hK⟩
  set π := fvd_R_pi a H X
  set ks := fvd_R_kstar a H K ms stop X
  have hks : ks ≤ K := fvd_R_first_le _ _
  have hmk : ms ks < fvd_o (fvd_R_obs X π) := lt_of_le_of_lt (hms hks) hK
  obtain ⟨k1, k2, k3, k4, -⟩ := fvd_R_T_props hπ hmk
  set t := fvd_R_tau a H K ms stop X with ht
  have htT : t = fvd_R_T a H (ms ks) X := rfl
  rw [← htT] at k2 k3 k4
  refine ⟨(fvd_R_fwd k2 k4).2, fun X' hagree hF => ?_⟩
  have hagree' : ∀ i ∈ Finset.Icc (-(t : ℤ)) (-1), X i = X' i := fun i hi => (hagree i hi).symm
  have hobs : fvd_R_obs X' t = fvd_R_obs X t := by
    unfold fvd_R_obs; rw [fvd_R_window_congr hagree]
  have h0 : (window X' (-(t : ℤ)) (-1)).burgers = [] := by
    rw [fvd_R_window_congr hagree]; exact fvd_R_J_lt k2
  rw [← hobs] at hF
  obtain ⟨hJ', hS'⟩ := fvd_R_bwd h0 hF
  have hn1 : 1 ≤ GMS.FK2.JH (shiftBy (-(t : ℤ)) X') (fvd_o (fvd_R_obs X' t)) := by
    rcases hF.1 with h | h
    · exact absurd h (by have := fvd_R_o_pos (fvd_R_obs X' t); omega)
    · exact h
  have htJ' : t < Jtime X' := by omega
  have hπt : π ≤ t := by rw [htT]; simp [fvd_R_T, π]
  -- the shield at `π` for `X'`
  obtain ⟨⟨ha, hH, hS⟩, -⟩ := fvd_R_pi_spec hπ
  have hagπ : ∀ i ∈ Finset.Icc (-(t : ℤ)) (-(π : ℤ) - 1), X' i = X i :=
    fvd_R_agree_sub hagree le_rfl (by omega)
  have hobsπ : fvd_R_obs X' π = fvd_R_obs X π := by
    unfold fvd_R_obs; rw [fvd_R_window_congr (fvd_R_agree_sub hagree (by omega) le_rfl)]
  have hwin : window X' (-(t : ℤ)) (-(π : ℤ) - 1) = window X (-(t : ℤ)) (-(π : ℤ) - 1) :=
    fvd_R_window_congr hagπ
  have hcond' : fvd_R_cond a H X' π := by
    refine ⟨ha, by rw [hobsπ]; exact hH, ?_⟩
    have e1 := fvd_R_shield_transfer X (k := π) (k' := t) (j := Jtime X) hπt k2.le k3
    rw [hS, eq_comm, Bool.and_eq_true] at e1
    have e2 := fvd_R_shield_transfer X' (k := π) (k' := t) (j := Jtime X') hπt htJ'.le
      (by rw [hwin]; exact k3)
    rw [e2, hwin, hobsπ, e1.1, hS', Bool.and_self]
  have hπle : fvd_R_pi a H X' ≤ π := fvd_R_pi_le_of (by omega) hcond'
  have hπeq : fvd_R_pi a H X' = π :=
    (fvd_R_pi_eq_of_agree (X := X) (X' := X') hπt k2 (by omega) htJ' hagree').symm
  -- the record times up to `ks` agree
  have hTk : ∀ k ≤ ks, fvd_R_T a H (ms k) X' = fvd_R_T a H (ms k) X := by
    intro k hk
    have hmk' : ms k ≤ ms ks := hms hk
    obtain ⟨e1, -⟩ := fvd_R_T_props hπ (lt_of_le_of_lt hmk' hmk)
    exact fvd_R_T_congr hπeq e1 (htT ▸ fvd_R_T_mono hπ hmk hmk') hagree'
  have hks' : fvd_R_kstar a H K ms stop X' = ks := by
    apply fvd_R_first_congr
    intro k hk
    have hT := hTk k hk
    have hle : fvd_R_T a H (ms k) X ≤ t := htT ▸ fvd_R_T_mono hπ hmk (hms hk)
    have : fvd_R_obs X' (fvd_R_T a H (ms k) X') = fvd_R_obs X (fvd_R_T a H (ms k) X) := by
      rw [hT]; unfold fvd_R_obs
      rw [fvd_R_window_congr (fvd_R_agree_sub hagree' (by omega) le_rfl)]
    rw [this]
  have hτ : fvd_R_tau a H K ms stop X' = t := by
    simp only [fvd_R_tau, hks']; exact hTk ks le_rfl
  refine ⟨⟨by rw [hπeq]; omega, by rw [hπeq, hobsπ]; exact hK⟩, hτ⟩

/-- The fixed-`m` case: `({T_m < J}, T_m)` is regular. -/
theorem fvd_R_regular_T (a H m : ℕ) : fvd_R_Regular (fvd_R_Tlt a H m) (fvd_R_T a H m) := by
  have h := fvd_R_regular_stop a H 0 (fun _ => m) (fun _ _ _ => le_rfl) (fun _ _ => False)
  have e1 : fvd_R_tau a H 0 (fun _ => m) (fun _ _ => False) = fvd_R_T a H m := by
    funext X; rfl
  rw [e1] at h
  rw [fvd_R_Tlt_eq]
  exact h

end FV
