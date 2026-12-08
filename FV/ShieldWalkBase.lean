import FV.ShieldDefs

/-!
# FV §5: the random clock — definitions and product-measure plumbing

Three-sequence model: coins `b : ℕ → Bool` (fair), the `H`-increments `y : ℕ → ℤ` read in
`H`-time and the `C`-increments `z : ℕ → ℤ` read in `C`-time, all iid.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace FV

/-! ## Definitions -/

/-- Partial sums of a walk. -/
def fvd_W_Z (s : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, s i

/-- `{τ_c > n}`: the walk stays `> -c` up to time `n`. -/
def fvd_W_surv (c n : ℕ) : Set (ℕ → ℤ) := {s | ∀ k ≤ n, -(c : ℤ) < fvd_W_Z s k}

/-- The law of the walk increments. -/
def fvd_W_Pw (p : unitInterval) : Measure (ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℕ => fvd_stepLaw p)

/-- `τ_h`: first time the walk is `≤ -h` (junk `0`). -/
def fvd_W_hit (s : ℕ → ℤ) (h : ℕ) : ℕ :=
  open scoped Classical in
  if hx : ∃ n, fvd_W_Z s n ≤ -(h : ℤ) then Nat.find hx else 0

/-- `S_n - min_{j ≤ n} S_j`. -/
def fvd_W_D (s : ℕ → ℤ) (n : ℕ) : ℤ :=
  fvd_W_Z s n - (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fvd_W_Z s)

/-- The fair coin. -/
def fvd_W_coin : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- The law of the coin sequence. -/
def fvd_W_Pb : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => fvd_W_coin)

/-- Number of `true` coins among the first `n`. -/
def fvd_W_cT (b : ℕ → Bool) (n : ℕ) : ℕ := ((Finset.range n).filter (fun i => b i = true)).card

/-- Number of `false` coins among the first `n`. -/
def fvd_W_cF (b : ℕ → Bool) (n : ℕ) : ℕ := ((Finset.range n).filter (fun i => b i = false)).card

/-- First `n` with at least `k` true coins among the first `n` (junk `0`). -/
def fvd_W_pos (b : ℕ → Bool) (k : ℕ) : ℕ :=
  open scoped Classical in
  if hx : ∃ n, k ≤ fvd_W_cT b n then Nat.find hx else 0

/-- Number of `false` coins before the `k`-th `true` coin. -/
def fvd_W_N (b : ℕ → Bool) (k : ℕ) : ℕ := fvd_W_cF b (fvd_W_pos b k)

/-- The clock `N_h = (# C-atoms before the T_h-th H-atom)`, as a function of `(b, y)`. -/
def fvd_W_clock (h : ℕ) (ω : (ℕ → Bool) × (ℕ → ℤ)) : ℕ := fvd_W_N ω.1 (fvd_W_hit ω.2 h)

/-- Law of `(b, y)`. -/
def fvd_W_Pc (p : unitInterval) : Measure ((ℕ → Bool) × (ℕ → ℤ)) := fvd_W_Pb.prod (fvd_W_Pw p)

/-- Law of `((b, y), z)`. -/
def fvd_W_P3 (p : unitInterval) : Measure (((ℕ → Bool) × (ℕ → ℤ)) × (ℕ → ℤ)) :=
  (fvd_W_Pc p).prod (fvd_W_Pw p)

/-- The interleaving map from the three sequences to the atom sequence. -/
def fvd_W_Phi (x : ((ℕ → Bool) × (ℕ → ℤ)) × (ℕ → ℤ)) : ℕ → Bool × ℤ := fun i =>
  (x.1.1 i, if x.1.1 i then x.1.2 (fvd_W_cT x.1.1 i) else x.2 (fvd_W_cF x.1.1 i))

/-- `(n+1)^{-β}`. -/
def fvd_W_g (β : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-β)

/-! ## Instances -/

instance fvd_W_coin_prob : IsProbabilityMeasure fvd_W_coin := by
  constructor
  simp only [fvd_W_coin, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.div_mul_cancel] <;> simp

instance fvd_W_Pb_prob : IsProbabilityMeasure fvd_W_Pb := by
  unfold fvd_W_Pb; infer_instance

instance fvd_W_Pw_prob (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] :
    IsProbabilityMeasure (fvd_W_Pw p) := by
  unfold fvd_W_Pw; infer_instance

instance fvd_W_Pc_prob (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] :
    IsProbabilityMeasure (fvd_W_Pc p) := by
  unfold fvd_W_Pc; infer_instance

instance fvd_W_P3_prob (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] :
    IsProbabilityMeasure (fvd_W_P3 p) := by
  unfold fvd_W_P3; infer_instance

instance fvd_W_atomLaw_prob (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] :
    IsProbabilityMeasure (fvd_atomLaw p) := by
  have : fvd_atomLaw p = fvd_W_coin.prod (fvd_stepLaw p) := rfl
  rw [this]; infer_instance

/-! ## Boxes and cylinders for `infinitePi` on a discrete space -/

section plumbing

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  (μ : Measure α) [IsProbabilityMeasure μ]

lemma fvd_W_box {ι : Type*} [Fintype ι] (g : ι → ℕ) (hg : Function.Injective g) (v : ι → α) :
    Measure.infinitePi (fun _ : ℕ => μ) {s | ∀ i, s (g i) = v i} = ∏ i, μ {v i} := by
  classical
  have ht : ∀ i, {a : α | ∀ j, g j = g i → a = v j} = {v i} := by
    intro i; ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => h i rfl, fun h j hj => by rw [hg hj]; exact h⟩
  have : {s : ℕ → α | ∀ i, s (g i) = v i} =
      Set.pi ↑(Finset.univ.image g) (fun k => {a | ∀ j, g j = k → a = v j}) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range]
    constructor
    · rintro h _ ⟨i, rfl⟩ j hj
      obtain rfl := hg hj; exact h j
    · intro h i
      exact h (g i) ⟨i, rfl⟩ i rfl
  have hm : ∀ k, MeasurableSet {a : α | ∀ j, g j = k → a = v j} := by
    intro k
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter (fun j => ?_)
    by_cases hj : g j = k
    · simp only [hj, forall_const]; exact measurableSet_eq
    · simp [hj]
  rw [this, Measure.infinitePi_pi _ (fun k _ => hm k), Finset.prod_image (fun i _ j _ h => hg h)]
  simp only [ht]

lemma fvd_W_cyl_map [Countable α] {ι : Type*} [Fintype ι] (g : ι → ℕ)
    (hg : Function.Injective g) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun s i => s (g i)) =
      Measure.pi (fun _ : ι => μ) := by
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton v), Measure.pi_singleton]
  convert fvd_W_box μ g hg v using 2
  ext s
  simp [funext_iff]

lemma fvd_W_cyl [Countable α] {ι : Type*} [Fintype ι] (g : ι → ℕ)
    (hg : Function.Injective g) (A : Set (ι → α)) :
    Measure.infinitePi (fun _ : ℕ => μ) {s | (fun i => s (g i)) ∈ A} =
      Measure.pi (fun _ : ι => μ) A := by
  rw [← fvd_W_cyl_map μ g hg, Measure.map_apply (by fun_prop) (Set.Countable.measurableSet
    (Set.to_countable A))]
  rfl


/-- Markov property at a deterministic time `k`, for cylinder events. -/
lemma fvd_W_markov [Countable α] (k m : ℕ) (A : Set (Fin k → α)) (B : Set (Fin m → α)) :
    Measure.infinitePi (fun _ : ℕ => μ)
        {s | (fun i : Fin k => s i) ∈ A ∧ (fun i : Fin m => s (k + i)) ∈ B} =
      Measure.pi (fun _ : Fin k => μ) A * Measure.pi (fun _ : Fin m => μ) B := by
  have hg : Function.Injective (Sum.elim (fun i : Fin k => (i : ℕ)) (fun i : Fin m => k + i)) := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hij
    · exact congrArg _ (Fin.ext hij)
    · omega
    · omega
    · exact congrArg _ (Fin.ext (by omega))
  have := fvd_W_cyl μ _ hg
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => α)) ⁻¹' (A ×ˢ B))
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · rw [← Measure.prod_prod, ← (measurePreserving_sumPiEquivProdPi
      (fun _ : Fin k ⊕ Fin m => μ)).map_eq, Measure.map_apply (MeasurableEquiv.measurable _)
      (Set.Countable.measurableSet (Set.to_countable _))]

/-- Shift invariance for cylinder events. -/
lemma fvd_W_shift [Countable α] (k m : ℕ) (B : Set (Fin m → α)) :
    Measure.infinitePi (fun _ : ℕ => μ) {s | (fun i : Fin m => s (k + i)) ∈ B} =
      Measure.pi (fun _ : Fin m => μ) B := by
  have := fvd_W_markov μ k m Set.univ B
  simpa using this

/-- The cylinder lemma for the initial segment. -/
lemma fvd_W_init [Countable α] (m : ℕ) (B : Set (Fin m → α)) :
    Measure.infinitePi (fun _ : ℕ => μ) {s | (fun i : Fin m => s i) ∈ B} =
      Measure.pi (fun _ : Fin m => μ) B :=
  fvd_W_cyl μ (fun i : Fin m => (i : ℕ)) Fin.val_injective B

end plumbing


/-! ## Measurability -/

lemma fvd_W_measurable_find {X : Type*} [MeasurableSpace X] (q : X → ℕ → Prop)
    [∀ x, DecidablePred (q x)] [∀ x, Decidable (∃ n, q x n)]
    (hq : ∀ n, MeasurableSet {x | q x n}) :
    Measurable (fun x => if hx : ∃ n, q x n then Nat.find hx else 0) := by
  apply measurable_to_countable'
  intro n
  have hE : MeasurableSet {x | ∃ n, q x n} := by
    rw [Set.ofPred_exists]; exact MeasurableSet.iUnion hq
  have : (fun x => if hx : ∃ n, q x n then Nat.find hx else 0) ⁻¹' {n} =
      ({x | q x n} ∩ ⋂ j ∈ Finset.range n, {x | q x j}ᶜ) ∪ ({x | ∃ n, q x n}ᶜ ∩ {_x | 0 = n}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
    by_cases hx : ∃ n, q x n
    · rw [dite_cond_eq_true (eq_true hx), Nat.find_eq_iff]
      simp only [hx, not_true_eq_false, false_and, or_false]
    · rw [dite_cond_eq_false (eq_false hx)]
      simp only [hx, not_false_eq_true, true_and]
      constructor
      · intro h; right; exact h
      · rintro (⟨h, -⟩ | h)
        · exact absurd ⟨n, h⟩ hx
        · exact h
  rw [this]
  refine (MeasurableSet.inter (hq n) ?_).union (hE.compl.inter ?_)
  · exact MeasurableSet.biInter (Set.to_countable _) (fun j _ => (hq j).compl)
  · by_cases h0 : 0 = n <;> simp [h0]

lemma fvd_W_measurable_Z (n : ℕ) : Measurable (fun s : ℕ → ℤ => fvd_W_Z s n) := by
  unfold fvd_W_Z
  exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)

lemma fvd_W_measurable_cT (n : ℕ) : Measurable (fun b : ℕ → Bool => fvd_W_cT b n) := by
  classical
  unfold fvd_W_cT
  simp_rw [Finset.card_filter]
  exact Finset.measurable_sum _ (fun i _ =>
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const)

lemma fvd_W_measurable_cF (n : ℕ) : Measurable (fun b : ℕ → Bool => fvd_W_cF b n) := by
  classical
  unfold fvd_W_cF
  simp_rw [Finset.card_filter]
  exact Finset.measurable_sum _ (fun i _ =>
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const)

lemma fvd_W_measurable_hit (h : ℕ) : Measurable (fun s : ℕ → ℤ => fvd_W_hit s h) := by
  unfold fvd_W_hit
  classical
  exact fvd_W_measurable_find (fun s n => fvd_W_Z s n ≤ -(h : ℤ))
    (fun n => measurableSet_le (fvd_W_measurable_Z n) measurable_const)

lemma fvd_W_measurable_pos (k : ℕ) : Measurable (fun b : ℕ → Bool => fvd_W_pos b k) := by
  unfold fvd_W_pos
  classical
  exact fvd_W_measurable_find (fun b n => k ≤ fvd_W_cT b n)
    (fun n => measurableSet_le measurable_const (fvd_W_measurable_cT n))

lemma fvd_W_measurable_N (k : ℕ) : Measurable (fun b : ℕ → Bool => fvd_W_N b k) := by
  unfold fvd_W_N
  have h2 : Measurable (fun b : ℕ → Bool => (b, fvd_W_pos b k)) :=
    measurable_id.prodMk (fvd_W_measurable_pos k)
  exact (measurable_from_prod_countable_left (f := fun q : (ℕ → Bool) × ℕ => fvd_W_cF q.1 q.2)
    (fun n => fvd_W_measurable_cF n)).comp h2

lemma fvd_W_measurable_clock (h : ℕ) : Measurable (fvd_W_clock h) := by
  unfold fvd_W_clock
  have h2 : Measurable (fun ω : (ℕ → Bool) × (ℕ → ℤ) => (ω.1, fvd_W_hit ω.2 h)) :=
    measurable_fst.prodMk ((fvd_W_measurable_hit h).comp measurable_snd)
  exact (measurable_from_prod_countable_left (f := fun q : (ℕ → Bool) × ℕ => fvd_W_N q.1 q.2)
    (fun n => fvd_W_measurable_N n)).comp h2

lemma fvd_W_measurableSet_surv (c n : ℕ) : MeasurableSet (fvd_W_surv c n) := by
  unfold fvd_W_surv
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter (fun k => ?_)
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter (fun _ => ?_)
  exact measurableSet_lt measurable_const (fvd_W_measurable_Z k)

lemma fvd_W_measurable_D (n : ℕ) : Measurable (fun s : ℕ → ℤ => fvd_W_D s n) := by
  have hinf : Measurable (fun s : ℕ → ℤ =>
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fvd_W_Z s)) := by
    have : (fun s : ℕ → ℤ => (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
        (fvd_W_Z s)) = (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
          (fun k s => fvd_W_Z s k) := by
      ext s; rw [Finset.inf'_apply]
    rw [this]
    refine Finset.inf'_induction _ _ (fun f hf g hg => ?_) (fun k _ => fvd_W_measurable_Z k)
    exact (measurable_of_countable (fun q : ℤ × ℤ => q.1 ⊓ q.2)).comp (hf.prodMk hg)
  unfold fvd_W_D
  exact (measurable_of_countable (fun q : ℤ × ℤ => q.1 - q.2)).comp
    ((fvd_W_measurable_Z n).prodMk hinf)

end FV
