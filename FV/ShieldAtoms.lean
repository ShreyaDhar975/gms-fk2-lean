import FV.ShieldAtomsLaw
import FV.ShieldAtomsWord

/-!
# FV §5.1: the exact independent-walk representation

Source: `source/finite_volume_proof_reviewed.tex`, l.1546-1640 (eqs. `rw-step`,
`rw-reflection`, `rw-survival`).

Main results (`0 < p < 1/2`):
* `fvd_A_stepLaw_prob` (A1): `fvd_stepLaw p` is a probability measure.
* `fvd_A_law` (A2): the backward atoms `fvd_A_atoms` are iid with law `fvd_atomLaw p`:
  `(mu p).map fvd_A_atoms = Measure.infinitePi (fun _ => fvd_atomLaw p)`.
* `fvd_A_ae_OW` (A3, eq. `rw-reflection`): a.s. `O_h = S^C_N − min_{j≤N} S^C_j` for all `h ≥ 1`.
* `fvd_A_ae_race` (A3, eq. `rw-survival`): a.s. `{J_h^H < J_c^C} ↔ fvd_race` for all `h, c ≥ 1`.
  This needs that `N_C` reaches every level a.s.; we carry `J_1^H < ∞` a.s. as the hypothesis
  `hJ : mu p (GMS.FK2.HJ 1) = 1` (which is GMS II's `GMS.FK2.mu_HJ_one`, available under
  `GMS.Imported.LevelCross` and a Skorokhod coupling; see `fvd_A_hJ_of`) and transfer it to
  cheeseburgers by colour symmetry.
* `fvd_A_transfer_race`, `fvd_A_transfer_gap`, `fvd_A_transfer_uncond` (A4).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA
open scoped Classical ENNReal

noncomputable section

namespace FV

/-! ## A1, A2 -/

/-- **A1** (eq. `rw-step`): the step law is a probability measure. -/
theorem fvd_A_stepLaw_prob (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    IsProbabilityMeasure (fvd_stepLaw p) :=
  fvd_A_stepLaw_isProb p hp0 (by linarith)

/-- **A2**: the backward atoms are iid with law `fvd_atomLaw p`. -/
theorem fvd_A_law (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    (mu p).map fvd_A_atoms = Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) :=
  fvd_A_map_atoms p hp0 (by linarith)

/-! ## Levels of `N_H`, `N_C` are reached a.s. -/

/-- `J_1^H < ∞` a.s. from GMS II (`GMS.FK2.mu_HJ_one`). -/
theorem fvd_A_hJ_of (hLC : GMS.Imported.LevelCross) {p : unitInterval} (C : GMS.Coupling p) :
    mu p (GMS.FK2.HJ 1) = 1 :=
  GMS.FK2.mu_HJ_one hLC C

lemma fvd_A_ae_NH (p : unitInterval) (hJ : mu p (GMS.FK2.HJ 1) = 1) :
    ∀ᵐ X ∂(mu p), ∀ m : ℕ, 1 ≤ m → ∃ j, 1 ≤ j ∧ GMS.FK2.NH X j = m := by
  rw [ae_all_iff]
  intro m
  by_cases hm : 1 ≤ m
  · have hms : MeasurableSet (GMS.FK2.HJ m) := (GMS.FK2.measurable_JH m) measurableSet_Ici
    have h1 : mu p (GMS.FK2.HJ m) = 1 := by rw [GMS.FK2.mu_HJ_pow p hm, hJ, one_pow]
    have hae : ∀ᵐ X ∂(mu p), X ∈ GMS.FK2.HJ m :=
      (ae_iff_measure_eq hms.nullMeasurableSet).2 (by rw [measure_univ]; exact h1)
    filter_upwards [hae] with X hX _
    exact GMS.FK2.exists_NH_of_JH hX
  · exact ae_of_all _ fun _ h => absurd h hm

lemma fvd_A_count_swap (l : List Burger) : (l.map Burger.swap).count .H = l.count .C := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [Burger.swap, ih]

lemma fvd_A_NH_swap (X : Seq) (j : ℕ) : GMS.FK2.NH (swapSeq X) j = GMS.FK2.NC X j := by
  unfold GMS.FK2.NH GMS.FK2.NC cB
  rw [Sheffield.Proved.Var.window_swap]
  exact fvd_A_count_swap _

lemma fvd_A_ae_NC (p : unitInterval) (hJ : mu p (GMS.FK2.HJ 1) = 1) :
    ∀ᵐ X ∂(mu p), ∀ m : ℕ, 1 ≤ m → ∃ j, 1 ≤ j ∧ GMS.FK2.NC X j = m := by
  have := (Sheffield.measurePreserving_swapSeq p).quasiMeasurePreserving.ae (fvd_A_ae_NH p hJ)
  filter_upwards [this] with X hX m hm
  obtain ⟨j, hj, he⟩ := hX m hm
  exact ⟨j, hj, by rwa [fvd_A_NH_swap] at he⟩

/-! ## A3: the a.s. event identities -/

/-- **A3, eq. `rw-reflection`**: a.s., `O_h` is the reflected `C`-walk at the first passage of
`S^H` at `-h`. -/
theorem fvd_A_ae_OW (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ h : ℕ, 1 ≤ h → (fvd_OW X h : ℤ) = fvd_gapO (fvd_A_atoms X) h := by
  filter_upwards [fvd_A_ae_OKn p] with X hX h hh
  exact fvd_A_OW_eq X hX hh

/-- **A3, eq. `rw-survival`**: a.s., `{J_h^H < J_c^C}` is the atom-level race event. -/
theorem fvd_A_ae_race (p : unitInterval) (hJ : mu p (GMS.FK2.HJ 1) = 1) :
    ∀ᵐ X ∂(mu p), ∀ h c : ℕ, 1 ≤ h → 1 ≤ c →
      (X ∈ fvd_raceW h c ↔ fvd_race (fvd_A_atoms X) h c) := by
  filter_upwards [fvd_A_ae_OKn p, fvd_A_ae_NC p hJ] with X hX hC h c hh hc
  exact fvd_A_race_iff X hX hh hc (hC c hc)

/-! ## Measurability on the atom space -/

lemma fvd_A_meas_fin {β : Type*} [MeasurableSpace β] (N : ℕ) {f : (ℕ → Bool × ℤ) → β}
    (hf : ∀ a a', (∀ i < N, a i = a' i) → f a = f a') : Measurable f := by
  have : f = (fun v : Fin N → Bool × ℤ => f (fun i => if h : i < N then v ⟨i, h⟩ else (true, 0))) ∘
      (fun a i => a i.1) := by
    funext a
    exact hf _ _ fun i hi => by simp [hi]
  rw [this]
  exact (measurable_of_countable _).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)

lemma fvd_A_meas_Swalk (t : Bool) (n : ℕ) : Measurable fun a : ℕ → Bool × ℤ => fvd_Swalk a t n :=
  fvd_A_meas_fin n fun a a' h => Finset.sum_congr rfl fun i hi => by
    rw [h i (Finset.mem_range.1 hi)]

lemma fvd_A_ms_int {f : (ℕ → Bool × ℤ) → ℤ} (hf : Measurable f) (P : ℤ → Prop) :
    MeasurableSet {a | P (f a)} :=
  hf (Set.to_countable {z : ℤ | P z}).measurableSet

lemma fvd_A_ms_SH (n : ℕ) (P : ℤ → Prop) : MeasurableSet {a : ℕ → Bool × ℤ | P (fvd_SH a n)} :=
  fvd_A_ms_int (fvd_A_meas_Swalk true n) P

lemma fvd_A_ms_SC (n : ℕ) (P : ℤ → Prop) : MeasurableSet {a : ℕ → Bool × ℤ | P (fvd_SC a n)} :=
  fvd_A_ms_int (fvd_A_meas_Swalk false n) P

lemma fvd_A_ms_race (h c : ℕ) : MeasurableSet {a : ℕ → Bool × ℤ | fvd_race a h c} := by
  have : {a : ℕ → Bool × ℤ | fvd_race a h c} = ⋃ n : ℕ,
      ((⋂ j ∈ Finset.range n, {a | -(h : ℤ) < fvd_SH a j}) ∩ {a | fvd_SH a n = -(h : ℤ)}) ∩
        ⋂ j ∈ Finset.range (n + 1), {a | -(c : ℤ) < fvd_SC a j} := by
    ext a
    simp only [fvd_race, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_range]
    constructor
    · rintro ⟨n, h1, h2, h3⟩; exact ⟨n, ⟨h1, h2⟩, fun j hj => h3 j (by omega)⟩
    · rintro ⟨n, ⟨h1, h2⟩, h3⟩; exact ⟨n, h1, h2, fun j hj => h3 j (by omega)⟩
  rw [this]
  refine MeasurableSet.iUnion fun n => (((Finset.range n).measurableSet_biInter fun j _ =>
    fvd_A_ms_SH j (fun z => -(h : ℤ) < z)).inter (fvd_A_ms_SH n (fun z => z = -(h : ℤ)))).inter
    ((Finset.range (n + 1)).measurableSet_biInter fun j _ =>
      fvd_A_ms_SC j (fun z => -(c : ℤ) < z))

lemma fvd_A_meas_hitH (h : ℕ) : Measurable fun a : ℕ → Bool × ℤ => fvd_hitH a h := by
  refine measurable_to_countable' fun n => ?_
  set S : Set (ℕ → Bool × ℤ) := ⋃ k : ℕ, {a | fvd_SH a k = -(h : ℤ)}
  have hS : MeasurableSet S := MeasurableSet.iUnion fun k => fvd_A_ms_SH k (fun z => z = -(h : ℤ))
  have : (fun a : ℕ → Bool × ℤ => fvd_hitH a h) ⁻¹' {n} =
      (S ∩ ({a | fvd_SH a n = -(h : ℤ)} ∩ ⋂ m ∈ Finset.range n, {a | fvd_SH a m ≠ -(h : ℤ)})) ∪
        (Sᶜ ∩ {_a | n = 0}) := by
    ext a
    have hSa : a ∈ S ↔ ∃ k, fvd_SH a k = -(h : ℤ) := by simp [S]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, hSa]
    unfold fvd_hitH
    by_cases hex : ∃ k, fvd_SH a k = -(h : ℤ)
    · rw [dif_pos hex, Nat.find_eq_iff]
      simp only [hex, true_and, not_true_eq_false, false_and, or_false]
    · rw [dif_neg hex]
      simp only [hex, false_and, not_false_eq_true, true_and, false_or]
      exact eq_comm
  rw [this]
  exact (hS.inter ((fvd_A_ms_SH n (fun z => z = -(h : ℤ))).inter ((Finset.range n).measurableSet_biInter fun m _ =>
    fvd_A_ms_SH m (fun z => z ≠ -(h : ℤ))))).union (hS.compl.inter (MeasurableSet.const (n = 0)))

lemma fvd_A_meas_gapO (h : ℕ) : Measurable fun a : ℕ → Bool × ℤ => fvd_gapO a h := by
  have : (fun a : ℕ → Bool × ℤ => fvd_gapO a h) =
      (fun q : (ℕ → Bool × ℤ) × ℕ => fvd_SC q.1 q.2 -
        (Finset.range (q.2 + 1)).inf' Finset.nonempty_range_add_one (fvd_SC q.1)) ∘
        (fun a => (a, fvd_hitH a h)) := rfl
  rw [this]
  refine (measurable_from_prod_countable_left fun N => ?_).comp
    (measurable_id.prodMk (fvd_A_meas_hitH h))
  refine fvd_A_meas_fin (N + 1) fun a a' hag => ?_
  have e : ∀ i ≤ N, fvd_SC a i = fvd_SC a' i := fun i hi => by
    unfold fvd_SC fvd_Swalk
    exact Finset.sum_congr rfl fun k hk => by rw [hag k (by simp at hk; omega)]
  simp only
  rw [e N le_rfl]
  congr 1
  exact Finset.inf'_congr _ rfl fun i hi => e i (by simp at hi; omega)

/-! ## A4: transfer to the atom model -/

lemma fvd_A_transfer_aux (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    {S : Set Seq} {T : Set (ℕ → Bool × ℤ)} (hT : MeasurableSet T)
    (hST : ∀ᵐ X ∂(mu p), X ∈ S ↔ fvd_A_atoms X ∈ T) :
    mu p S = Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) T := by
  rw [← fvd_A_law p hp0 hp, Measure.map_apply fvd_A_measurable_atoms hT]
  refine measure_congr ?_
  filter_upwards [hST] with X hX
  exact hX

/-- **A4 (race)**: `P[J_h^H < J_c^C]` in the atom model. -/
theorem fvd_A_transfer_race (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    (hJ : mu p (GMS.FK2.HJ 1) = 1) {h c : ℕ} (hh : 1 ≤ h) (hc : 1 ≤ c) :
    mu p (fvd_raceW h c) =
      Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) {a | fvd_race a h c} := by
  refine fvd_A_transfer_aux p hp0 hp (fvd_A_ms_race h c) ?_
  filter_upwards [fvd_A_ae_race p hJ] with X hX
  exact hX h c hh hc

/-- **A4 (gap)**: `P[J_h^H < J_c^C, O_h < δh]` in the atom model. -/
theorem fvd_A_transfer_gap (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    (hJ : mu p (GMS.FK2.HJ 1) = 1) {h c : ℕ} (hh : 1 ≤ h) (hc : 1 ≤ c) (δ : ℝ) :
    mu p (fvd_raceW h c ∩ {X | (fvd_OW X h : ℝ) < δ * h}) =
      Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p)
        {a | fvd_race a h c ∧ (fvd_gapO a h : ℝ) < δ * h} := by
  refine fvd_A_transfer_aux p hp0 hp ((fvd_A_ms_race h c).inter
    (fvd_A_ms_int (fvd_A_meas_gapO h) fun z => (z : ℝ) < δ * h)) ?_
  filter_upwards [fvd_A_ae_race p hJ, fvd_A_ae_OW p] with X hX hO
  change (X ∈ fvd_raceW h c ∧ (fvd_OW X h : ℝ) < δ * h) ↔
    (fvd_race (fvd_A_atoms X) h c ∧ (fvd_gapO (fvd_A_atoms X) h : ℝ) < δ * h)
  rw [hX h c hh hc, ← hO h hh]
  push_cast; exact Iff.rfl

/-- **A4 (unconditioned gap)**: `P[O_m ≤ δm]` in the atom model (`m ≥ 1`). -/
theorem fvd_A_transfer_uncond (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) :
    mu p {X | (fvd_OW X m : ℝ) ≤ δ * m} =
      Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) {a | (fvd_gapO a m : ℝ) ≤ δ * m} := by
  refine fvd_A_transfer_aux p hp0 hp
    (fvd_A_ms_int (fvd_A_meas_gapO m) fun z => (z : ℝ) ≤ δ * m) ?_
  filter_upwards [fvd_A_ae_OW p] with X hO
  rw [← hO m hm]
  push_cast; exact Iff.rfl

end FV
