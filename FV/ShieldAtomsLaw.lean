import FV.ShieldAtomsBase

/-!
# FV §5.1: the law of the backward atom decomposition

* `fvd_A_stepLaw_isProb`: the step law (eq. `rw-step`) is a probability measure.
* `fvd_A_map_val`: the first atom has law `fvd_atomLaw p`.
* `fvd_A_mu_P`: regeneration: `P[OKn n, atoms i ∈ B i ∀ i < n] = ∏ atomLaw (B i)`.
* `fvd_A_map_atoms`: the atoms are iid with law `fvd_atomLaw p`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA
open scoped Classical ENNReal

noncomputable section

namespace FV

open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

lemma fvd_A_symLaw_burger (p : unitInterval) (b : Burger) :
    symLaw p {.burger b} = ENNReal.ofReal (1 / 4) := by
  cases b <;> simp [symLaw, Set.indicator]

lemma fvd_A_symLaw_order (p : unitInterval) (b : Burger) :
    symLaw p {.order b} = ENNReal.ofReal ((1 - p) / 4) := by
  cases b <;> simp [symLaw, Set.indicator]

lemma fvd_A_symLaw_flex (p : unitInterval) :
    symLaw p {.flex} = ENNReal.ofReal (p / 2) := by
  simp [symLaw, Set.indicator]

/-- Measurability of events about the match of `Y 0`. -/
lemma fvd_A_ms_match0 (P : Sym → ℕ → Prop) :
    MeasurableSet {Y : Seq | Y 0 = .flex ∧ ∃ m, IsMatch Y m 0 ∧ P (Y m) (window Y m 0).length} := by
  have : {Y : Seq | Y 0 = .flex ∧ ∃ m, IsMatch Y m 0 ∧ P (Y m) (window Y m 0).length} =
      ⋃ m : ℤ, {Y : Seq | Y 0 = .flex ∧ IsMatch Y m 0 ∧ P (Y m) (window Y m 0).length} := by
    ext Y; simp
  rw [this]
  refine MeasurableSet.iUnion fun m => ?_
  refine DepOn.measurableSet (T := insert 0 (insert m (Finset.Icc m 0))) ?_
  intro X X' h
  have h0 : X 0 = X' 0 := h 0 (by simp)
  have hm : X m = X' m := h m (by simp)
  have hw : window X m 0 = window X' m 0 :=
    GMS.FK2.window_congr_Icc fun i hi => h i (by simp [hi])
  simp only [Set.mem_ofPred_eq, h0, hm, hw]
  rw [Sheffield.isMatch_congr (fun k hk1 hk2 => h k (by simp [Finset.mem_Icc, hk1, hk2]))]

lemma fvd_A_ms_xi (k : ℕ) : MeasurableSet (fvd_xiEvent k) :=
  fvd_A_ms_match0 (fun _ l => l = k)

lemma fvd_A_xi_disj : Pairwise (Function.onFun Disjoint fvd_xiEvent) := by
  intro a b hab
  refine Set.disjoint_left.2 fun X ha hb => hab ?_
  obtain ⟨-, m, hm, rfl⟩ := ha
  obtain ⟨-, m', hm', rfl⟩ := hb
  rw [Sheffield.Proved.AM.isMatch_inj X hm hm']

lemma fvd_A_iUnion_xi (p : unitInterval) :
    mu p (⋃ k, fvd_xiEvent k) = ENNReal.ofReal (p / 2) := by
  rw [← fvd_A_symLaw_flex, ← GMS.FK2.mu_coord p 0]
  refine measure_congr ?_
  filter_upwards [ae_flex_match p] with X hX
  simp only [Set.mem_iUnion, fvd_xiEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, h, -⟩; exact h
  · intro h
    obtain ⟨m, -, hm⟩ := hX 0 h
    exact ⟨_, h, m, hm, rfl⟩

lemma fvd_A_term (p : unitInterval) (hp0 : 0 < (p : ℝ)) (k : ℕ) :
    ENNReal.ofReal (p / 2 * fvd_xiProb p k) = mu p (fvd_xiEvent k) := by
  unfold fvd_xiProb
  rw [GMS.FK2.mu_coord p 0, fvd_A_symLaw_flex, ENNReal.toReal_ofReal (by positivity),
    mul_div_cancel₀ _ (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma fvd_A_tsum_xi (p : unitInterval) :
    ∑' k, mu p (fvd_xiEvent k) = ENNReal.ofReal (p / 2) := by
  rw [← measure_iUnion fvd_A_xi_disj fvd_A_ms_xi, fvd_A_iUnion_xi]

theorem fvd_A_stepLaw_isProb (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    IsProbabilityMeasure (fvd_stepLaw p) := by
  constructor
  simp only [fvd_stepLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [fvd_A_term p hp0]
  rw [fvd_A_tsum_xi, ← ENNReal.ofReal_add (by norm_num) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_one]
  congr 1; ring


/-! ## a.s. well-definedness -/

lemma fvd_A_ae_OK_shift (p : unitInterval) : ∀ᵐ X ∂(mu p), ∀ s : ℤ, fvd_A_OK (shiftBy s X) := by
  filter_upwards [ae_flex_match p] with X hX s hF
  obtain ⟨m, -, hm⟩ := hX (-1 + s) hF
  have h' : IsMatch (shiftBy s X) (m - s) (-1) := by
    rw [Sheffield.Proved.VC.isMatch_shiftBy, sub_add_cancel]; exact hm
  have hlt := hm.1
  refine ⟨(-(m - s)).toNat, ?_⟩
  rw [show (-(((-(m - s)).toNat : ℕ) : ℤ)) = m - s by omega]
  exact h'

lemma fvd_A_ae_OK (p : unitInterval) : ∀ᵐ X ∂(mu p), fvd_A_OK X := by
  filter_upwards [fvd_A_ae_OK_shift p] with X hX
  have := hX 0
  rwa [show shiftBy 0 X = X from funext fun i => by simp [shiftBy]] at this

lemma fvd_A_ae_OKn (p : unitInterval) : ∀ᵐ X ∂(mu p), ∀ n, fvd_A_OKn n X := by
  filter_upwards [fvd_A_ae_OK_shift p] with X hX n
  rw [fvd_A_OKn_iff]
  intro i _
  rw [fvd_A_iterate]; exact hX _

/-! ## The one-atom law -/

/-- `true ↦ H`, `false ↦ C`. -/
def fvd_A_burOf : Bool → Burger
  | true => .H
  | false => .C

lemma fvd_A_bool_eq_iff (b : Burger) (t : Bool) : fvd_A_bool b = t ↔ b = fvd_A_burOf t := by
  cases b <;> cases t <;> simp [fvd_A_bool, fvd_A_burOf]

lemma fvd_A_val_flex {X : Seq} (hF : X (-1) = .flex) (hOK : fvd_A_OK X) :
    ∃ b, X (-(fvd_A_len X : ℤ)) = .burger b ∧
      fvd_A_val X = (fvd_A_bool b.swap, ((window X (-(fvd_A_len X : ℤ)) (-1)).length : ℤ)) := by
  have hm := fvd_A_match_len hF hOK
  obtain ⟨b, hb, -⟩ := hm.2
  exact ⟨b, hb, fvd_A_valAt_flex hF hb⟩

lemma fvd_A_val_iff {X : Seq} (hOK : fvd_A_OK X) (t : Bool) (z : ℤ) :
    fvd_A_val X = (t, z) ↔
      ((X (-1) = .flex ∧ ∃ m, IsMatch X m (-1) ∧
          (X m = .burger (fvd_A_burOf t).swap ∧ ((window X m (-1)).length : ℤ) = z)) ∨
        (X (-1) = .burger (fvd_A_burOf t) ∧ z = -1)) ∨
      (X (-1) = .order (fvd_A_burOf t) ∧ z = 1) := by
  rcases hx : X (-1) with b | b | _
  · have : fvd_A_val X = (fvd_A_bool b, -1) := by
      unfold fvd_A_val; exact fvd_A_valAt_burger hx
    rw [this, Prod.mk.injEq, fvd_A_bool_eq_iff]
    simp only [reduceCtorEq, false_and, false_or, Sym.burger.injEq, or_false]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  · have : fvd_A_val X = (fvd_A_bool b, 1) := by
      unfold fvd_A_val; exact fvd_A_valAt_order hx
    rw [this, Prod.mk.injEq, fvd_A_bool_eq_iff]
    simp only [reduceCtorEq, false_and, false_or, Sym.order.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  · obtain ⟨b, hb, hv⟩ := fvd_A_val_flex hx hOK
    have hm := fvd_A_match_len hx hOK
    rw [hv, Prod.mk.injEq, fvd_A_bool_eq_iff]
    simp only [reduceCtorEq, false_and, or_false, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨_, hm, ?_, h2⟩
      rw [hb, ← h1, Sheffield.Proved.Var.bswap_swap]
    · rintro ⟨m, hm', h1, h2⟩
      have e := Sheffield.Proved.AM.isMatch_inj X hm' hm
      subst e
      rw [hb] at h1
      cases h1
      exact ⟨by rw [Sheffield.Proved.Var.bswap_swap], h2⟩

/-- `{Y 0 = F, matched burger of type b, reduced length z}`. -/
def fvd_A_E (b : Burger) (z : ℤ) : Set Seq :=
  {Y : Seq | Y 0 = .flex ∧ ∃ m, IsMatch Y m 0 ∧
    (Y m = .burger b ∧ ((window Y m 0).length : ℤ) = z)}

/-- `{Y 0 = F, reduced length of its excursion z}`. -/
def fvd_A_xiZ (z : ℤ) : Set Seq :=
  {Y : Seq | Y 0 = .flex ∧ ∃ m, IsMatch Y m 0 ∧ ((window Y m 0).length : ℤ) = z}

lemma fvd_A_ms_E (b : Burger) (z : ℤ) : MeasurableSet (fvd_A_E b z) :=
  fvd_A_ms_match0 (fun s l => s = .burger b ∧ (l : ℤ) = z)

lemma fvd_A_ms_xiZ (z : ℤ) : MeasurableSet (fvd_A_xiZ z) :=
  fvd_A_ms_match0 (fun _ l => (l : ℤ) = z)

lemma fvd_A_swap_E (b : Burger) (z : ℤ) : swapSeq ⁻¹' fvd_A_E b z = fvd_A_E b.swap z := by
  ext Y
  simp only [fvd_A_E, Set.mem_preimage, Set.mem_ofPred_eq, Sheffield.Proved.Var.isMatch_swap_iff,
    Sheffield.Proved.Var.window_swap]
  have hlen : ∀ r : Reduced, (Sheffield.Proved.Var.swapR r).length = r.length := by
    intro r; simp [Sheffield.Proved.Var.swapR, Reduced.length]
  have h0 : swapSeq Y 0 = .flex ↔ Y 0 = .flex := by
    simp only [swapSeq]; rcases Y 0 with c | c | _ <;> simp [Sym.swap]
  have hm : ∀ m, swapSeq Y m = .burger b ↔ Y m = .burger b.swap := by
    intro m; simp only [swapSeq]
    rcases Y m with c | c | _ <;> simp [Sym.swap]
    constructor
    · rintro rfl; rw [Sheffield.Proved.Var.bswap_swap]
    · rintro rfl; rw [Sheffield.Proved.Var.bswap_swap]
  simp only [hlen, h0, hm]

lemma fvd_A_mu_E_swap (p : unitInterval) (b : Burger) (z : ℤ) :
    mu p (fvd_A_E b z) = mu p (fvd_A_E b.swap z) := by
  rw [← fvd_A_swap_E, (Sheffield.measurePreserving_swapSeq p).measure_preimage
    (fvd_A_ms_E b z).nullMeasurableSet]

lemma fvd_A_E_union (z : ℤ) : fvd_A_E .H z ∪ fvd_A_E .C z = fvd_A_xiZ z := by
  ext Y
  simp only [fvd_A_E, fvd_A_xiZ, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h0, m, hm, -, h⟩ | ⟨h0, m, hm, -, h⟩) <;> exact ⟨h0, m, hm, h⟩
  · rintro ⟨h0, m, hm, h⟩
    obtain ⟨c, hc, -⟩ := hm.2
    cases c
    · exact Or.inr ⟨h0, m, hm, hc, h⟩
    · exact Or.inl ⟨h0, m, hm, hc, h⟩

lemma fvd_A_E_disj (z : ℤ) : Disjoint (fvd_A_E .H z) (fvd_A_E .C z) := by
  refine Set.disjoint_left.2 fun Y ⟨_, m, hm, h1, _⟩ ⟨_, m', hm', h2, _⟩ => ?_
  rw [Sheffield.Proved.AM.isMatch_inj Y hm hm', h2] at h1
  cases h1

lemma fvd_A_mu_E (p : unitInterval) (b : Burger) (z : ℤ) :
    2 * mu p (fvd_A_E b z) = mu p (fvd_A_xiZ z) := by
  rw [← fvd_A_E_union, measure_union (fvd_A_E_disj z) (fvd_A_ms_E _ z),
    fvd_A_mu_E_swap p .H, two_mul]
  cases b <;> simp [Burger.swap, fvd_A_mu_E_swap p .C]

lemma fvd_A_mu_xiZ (p : unitInterval) (z : ℤ) :
    mu p (fvd_A_xiZ z) = ∑' k : ℕ, mu p (fvd_xiEvent k) * Measure.dirac (k : ℤ) {z} := by
  have : fvd_A_xiZ z = ⋃ k : ℕ, {Y | Y ∈ fvd_xiEvent k ∧ (k : ℤ) = z} := by
    ext Y
    simp only [fvd_A_xiZ, fvd_xiEvent, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, m, hm, h⟩; exact ⟨_, ⟨h0, m, hm, rfl⟩, h⟩
    · rintro ⟨k, ⟨h0, m, hm, rfl⟩, h⟩; exact ⟨h0, m, hm, h⟩
  rw [this, measure_iUnion]
  · refine tsum_congr fun k => ?_
    by_cases hk : (k : ℤ) = z
    · simp [hk]
    · simp [hk, Set.indicator]
  · intro a b hab
    exact Disjoint.mono (fun Y h => h.1) (fun Y h => h.1) (fvd_A_xi_disj hab)
  · intro k
    by_cases hk : (k : ℤ) = z
    · simp only [hk, and_true, Set.ofPred_mem_eq]; exact fvd_A_ms_xi k
    · simp [hk]

lemma fvd_A_stepLaw_single (p : unitInterval) (hp0 : 0 < (p : ℝ)) (z : ℤ) :
    fvd_stepLaw p {z} = (if z = -1 then ENNReal.ofReal (1 / 2) else 0) +
      (if z = 1 then ENNReal.ofReal ((1 - p) / 2) else 0) + mu p (fvd_A_xiZ z) := by
  simp only [fvd_stepLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.sum_apply _ (measurableSet_singleton z)]
  simp_rw [fvd_A_term p hp0, fvd_A_mu_xiZ]
  congr 2
  · by_cases h : z = -1
    · simp [h]
    · simp [h, Set.indicator, Ne.symm h]
  · by_cases h : z = 1
    · simp [h]
    · simp [h, Set.indicator, Ne.symm h]

lemma fvd_A_half_mul (a : ℝ) :
    (1 / 2 : ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal (a / 2) := by
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

lemma fvd_A_atomLaw_single (p : unitInterval) (t : Bool) (z : ℤ) :
    fvd_atomLaw p {(t, z)} = (1 / 2 : ℝ≥0∞) * fvd_stepLaw p {z} := by
  rw [← Set.singleton_prod_singleton, fvd_atomLaw, Measure.prod_prod]
  congr 1
  cases t <;> simp

lemma fvd_A_S3 (b : Burger) (z : ℤ) :
    {X : Seq | X (-1) = .flex ∧ ∃ m, IsMatch X m (-1) ∧
      (X m = .burger b ∧ ((window X m (-1)).length : ℤ) = z)} =
      shiftBy (-1) ⁻¹' fvd_A_E b z := by
  ext X
  simp only [fvd_A_E, Set.mem_preimage, Set.mem_ofPred_eq, Sheffield.Proved.VC.isMatch_shiftBy,
    Sheffield.Proved.VC.window_shiftBy]
  have e : ∀ m, shiftBy (-1) X m = X (m + -1) := fun _ => rfl
  simp only [e, zero_add]
  constructor
  · rintro ⟨h0, m, h⟩
    exact ⟨h0, m + 1, by simpa using h⟩
  · rintro ⟨h0, m, h⟩
    exact ⟨h0, m + -1, h⟩

lemma fvd_A_mu_coordProp (p : unitInterval) (s : Sym) (c : Prop) :
    mu p {X : Seq | X (-1) = s ∧ c} = if c then symLaw p {s} else 0 := by
  by_cases hc : c
  · simp only [hc, and_true, ite_true]; exact GMS.FK2.mu_coord p (-1) s
  · simp [hc]

lemma fvd_A_ms_coordProp (s : Sym) (c : Prop) :
    MeasurableSet {X : Seq | X (-1) = s ∧ c} := by
  by_cases hc : c
  · simp only [hc, and_true]
    exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  · simp [hc]

set_option linter.unusedVariables false in
theorem fvd_A_map_val (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (mu p).map fvd_A_val = fvd_atomLaw p := by
  refine Measure.ext_of_singleton fun ⟨t, z⟩ => ?_
  rw [Measure.map_apply fvd_A_measurable_val (measurableSet_singleton _)]
  set b' := (fvd_A_burOf t).swap
  have hae : fvd_A_val ⁻¹' {(t, z)} =ᵐ[mu p]
      ((shiftBy (-1) ⁻¹' fvd_A_E b' z) ∪ {X : Seq | X (-1) = .burger (fvd_A_burOf t) ∧ z = -1}) ∪
        {X : Seq | X (-1) = .order (fvd_A_burOf t) ∧ z = 1} := by
    filter_upwards [fvd_A_ae_OK p] with X hX
    rw [← fvd_A_S3]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
    exact fvd_A_val_iff hX t z
  rw [measure_congr hae, measure_union, measure_union, fvd_A_mu_coordProp, fvd_A_mu_coordProp,
    (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage (fvd_A_ms_E _ _).nullMeasurableSet,
    fvd_A_atomLaw_single p, fvd_A_stepLaw_single p hp0, ← fvd_A_mu_E p b' z,
    fvd_A_symLaw_burger, fvd_A_symLaw_order]
  · have h2 : (1 / 2 : ℝ≥0∞) * (2 * mu p (fvd_A_E b' z)) = mu p (fvd_A_E b' z) := by
      rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    have h1 : (1 / 2 : ℝ≥0∞) * (if z = -1 then ENNReal.ofReal (1 / 2) else 0) =
        if z = -1 then ENNReal.ofReal (1 / 4) else 0 := by
      split_ifs
      · rw [fvd_A_half_mul _]; norm_num
      · simp
    have h3 : (1 / 2 : ℝ≥0∞) * (if z = 1 then ENNReal.ofReal ((1 - p) / 2) else 0) =
        if z = 1 then ENNReal.ofReal ((1 - p) / 4) else 0 := by
      split_ifs
      · rw [fvd_A_half_mul _]; congr 1; ring
      · simp
    rw [mul_add, mul_add, h1, h2, h3]
    ring_nf
  · exact Set.disjoint_left.2 fun X h1 h2 => by
      have : X (-1) = .flex := h1.1
      rw [h2.1] at this; cases this
  · exact fvd_A_ms_coordProp _ _
  · exact Set.disjoint_left.2 fun X h1 h2 => by
      rcases h1 with h1 | h1
      · have : X (-1) = .flex := h1.1
        rw [h2.1] at this; cases this
      · have e := h2.1; rw [h1.1] at e; cases e
  · exact fvd_A_ms_coordProp _ _

/-! ## Regeneration -/

/-- `{OK, len = j, val ∈ B₀}`. -/
def fvd_A_Aj (B₀ : Set (Bool × ℤ)) (j : ℕ) : Set Seq :=
  {X | fvd_A_OK X ∧ fvd_A_len X = j ∧ fvd_A_val X ∈ B₀}

/-- `{OKn n, time n = L, atoms i ∈ B i for i < n}`. -/
def fvd_A_QL (n L : ℕ) (B : ℕ → Set (Bool × ℤ)) : Set Seq :=
  {X | fvd_A_OKn n X ∧ fvd_A_time n X = L ∧ ∀ i < n, fvd_A_atoms X i ∈ B i}

/-- `{OKn n, atoms i ∈ B i for i < n}`. -/
def fvd_A_P (n : ℕ) (B : ℕ → Set (Bool × ℤ)) : Set Seq :=
  {X | fvd_A_OKn n X ∧ ∀ i < n, fvd_A_atoms X i ∈ B i}

lemma fvd_A_dep_Aj (B₀ : Set (Bool × ℤ)) (j : ℕ) :
    DepOn (Finset.Icc (-(j : ℤ)) (-1)) (fvd_A_Aj B₀ j) := by
  have key : ∀ X X' : Seq, (∀ i ∈ Finset.Icc (-(j : ℤ)) (-1), X i = X' i) →
      X ∈ fvd_A_Aj B₀ j → X' ∈ fvd_A_Aj B₀ j := by
    rintro X X' h ⟨hOK, hj, hv⟩
    obtain ⟨a, b, c⟩ := fvd_A_congr1 hOK hj h
    exact ⟨a, b, c ▸ hv⟩
  exact fun X X' h => ⟨key X X' h, key X' X fun i hi => (h i hi).symm⟩

lemma fvd_A_dep_QL (n L : ℕ) (B : ℕ → Set (Bool × ℤ)) :
    DepOn (Finset.Icc (-(L : ℤ)) (-1)) (fvd_A_QL n L B) := by
  have key : ∀ X X' : Seq, (∀ i ∈ Finset.Icc (-(L : ℤ)) (-1), X i = X' i) →
      X ∈ fvd_A_QL n L B → X' ∈ fvd_A_QL n L B := by
    rintro X X' h ⟨hOK, hL, hv⟩
    obtain ⟨a, b, c⟩ := fvd_A_congr hOK hL h
    exact ⟨a, b, fun i hi => (c i hi).symm ▸ hv i hi⟩
  exact fun X X' h => ⟨key X X' h, key X' X fun i hi => (h i hi).symm⟩

lemma fvd_A_dep_QL_shift (n j L : ℕ) (B : ℕ → Set (Bool × ℤ)) :
    DepOn (Finset.Icc (-(j : ℤ) - L) (-(j : ℤ) - 1)) (shiftBy (-(j : ℤ)) ⁻¹' fvd_A_QL n L B) := by
  intro X X' h
  refine fvd_A_dep_QL n L B _ _ fun i hi => ?_
  simp only [shiftBy]
  apply h
  simp only [Finset.mem_Icc] at hi ⊢; omega

lemma fvd_A_P_succ_eq (n : ℕ) (B : ℕ → Set (Bool × ℤ)) :
    fvd_A_P (n + 1) B =
      ⋃ j : ℕ, ⋃ L : ℕ, fvd_A_Aj (B 0) j ∩
        shiftBy (-(j : ℤ)) ⁻¹' fvd_A_QL n L (fun i => B (i + 1)) := by
  ext X
  simp only [fvd_A_P, fvd_A_Aj, fvd_A_QL, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_ofPred_eq, fvd_A_OKn]
  constructor
  · rintro ⟨⟨hOK, hOKn⟩, hB⟩
    refine ⟨fvd_A_len X, fvd_A_time n (fvd_A_shift X), ⟨hOK, rfl, hB 0 (by omega)⟩, hOKn, rfl,
      fun i hi => ?_⟩
    have := hB (i + 1) (by omega)
    rwa [fvd_A_atoms_succ] at this
  · rintro ⟨j, L, ⟨hOK, hj, hv⟩, hOKn, -, hB⟩
    have hs : fvd_A_shift X = shiftBy (-(j : ℤ)) X := by rw [fvd_A_shift, hj]
    refine ⟨⟨hOK, hs ▸ hOKn⟩, fun i hi => ?_⟩
    rcases i with _ | i
    · exact hv
    · rw [fvd_A_atoms_succ, hs]; exact hB i (by omega)

lemma fvd_A_mu_A (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (B₀ : Set (Bool × ℤ)) : ∑' j, mu p (fvd_A_Aj B₀ j) = fvd_atomLaw p B₀ := by
  rw [← measure_iUnion, ← fvd_A_map_val p hp0 hp1,
    Measure.map_apply fvd_A_measurable_val (Set.to_countable B₀).measurableSet]
  · refine measure_congr ?_
    filter_upwards [fvd_A_ae_OK p] with X hX
    simp only [fvd_A_Aj, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨_, hX, rfl, h⟩⟩
  · intro a b hab
    refine Set.disjoint_left.2 fun X ha hb => hab ?_
    rw [← ha.2.1, ← hb.2.1]
  · exact fun j => (fvd_A_dep_Aj B₀ j).measurableSet

lemma fvd_A_mu_P_eq (p : unitInterval) (n : ℕ) (B : ℕ → Set (Bool × ℤ)) :
    ∑' L, mu p (fvd_A_QL n L B) = mu p (fvd_A_P n B) := by
  rw [← measure_iUnion]
  · congr 1
    ext X
    simp only [fvd_A_QL, fvd_A_P, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨_, h1, rfl, h2⟩⟩
  · intro a b hab
    refine Set.disjoint_left.2 fun X ha hb => hab ?_
    rw [← ha.2.1, ← hb.2.1]
  · exact fun L => (fvd_A_dep_QL n L B).measurableSet

lemma fvd_A_mu_P_succ (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (n : ℕ)
    (B : ℕ → Set (Bool × ℤ)) :
    mu p (fvd_A_P (n + 1) B) = fvd_atomLaw p (B 0) * mu p (fvd_A_P n (fun i => B (i + 1))) := by
  rw [← fvd_A_mu_A p hp0 hp1, ← fvd_A_mu_P_eq p n (fun i => B (i + 1)), ← ENNReal.tsum_mul_right, fvd_A_P_succ_eq,
    measure_iUnion]
  · refine tsum_congr fun j => ?_
    rw [measure_iUnion, ← ENNReal.tsum_mul_left]
    · refine tsum_congr fun L => ?_
      have hd : Disjoint (Finset.Icc (-(j : ℤ)) (-1)) (Finset.Icc (-(j : ℤ) - L) (-(j : ℤ) - 1)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [indep_inter p hd (fvd_A_dep_Aj _ j) (fvd_A_dep_QL_shift n j L _),
        (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage
          (fvd_A_dep_QL n L _).measurableSet.nullMeasurableSet]
    · intro a b hab
      refine Set.disjoint_left.2 fun X ha hb => hab ?_
      rw [← ha.2.2.1, ← hb.2.2.1]
    · exact fun L => (fvd_A_dep_Aj _ j).measurableSet.inter
        (fvd_A_dep_QL_shift n j L _).measurableSet
  · intro a b hab
    refine Set.disjoint_left.2 fun X ha hb => hab ?_
    simp only [Set.mem_iUnion] at ha hb
    obtain ⟨_, h1⟩ := ha; obtain ⟨_, h2⟩ := hb
    rw [← h1.1.2.1, ← h2.1.2.1]
  · exact fun j => MeasurableSet.iUnion fun L => (fvd_A_dep_Aj _ j).measurableSet.inter
      (fvd_A_dep_QL_shift n j L _).measurableSet

/-- **Regeneration / iid structure of the atoms.** -/
theorem fvd_A_mu_P (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (n : ℕ) :
    ∀ B : ℕ → Set (Bool × ℤ),
      mu p {X | fvd_A_OKn n X ∧ ∀ i < n, fvd_A_atoms X i ∈ B i} =
        ∏ i ∈ Finset.range n, fvd_atomLaw p (B i) := by
  induction n with
  | zero => intro B; simp [fvd_A_OKn]
  | succ n ih =>
    intro B
    have := fvd_A_mu_P_succ p hp0 hp1 n B
    simp only [fvd_A_P] at this
    rw [this, ih, Finset.prod_range_succ', mul_comm]

/-! ## The law of the atom sequence -/

theorem fvd_A_atomLaw_isProb (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    IsProbabilityMeasure (fvd_atomLaw p) := by
  have : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)) := by
    constructor
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, measure_univ,
      smul_eq_mul, one_add_one_eq_two, one_div]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have := fvd_A_stepLaw_isProb p hp0 hp1
  unfold fvd_atomLaw
  infer_instance

/-- **The atoms are iid with law `fvd_atomLaw p`.** -/
theorem fvd_A_map_atoms (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (mu p).map fvd_A_atoms = Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) := by
  have := fvd_A_atomLaw_isProb p hp0 hp1
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply fvd_A_measurable_atoms (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  set n := s.sup id + 1
  set B : ℕ → Set (Bool × ℤ) := fun i => if i ∈ s then t i else Set.univ
  have hsn : ∀ i ∈ s, i < n := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hae : fvd_A_atoms ⁻¹' Set.pi (↑s) t =ᵐ[mu p]
      {X | fvd_A_OKn n X ∧ ∀ i < n, fvd_A_atoms X i ∈ B i} := by
    filter_upwards [fvd_A_ae_OKn p] with X hX
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, B]
    constructor
    · intro h
      refine ⟨hX n, fun i _ => ?_⟩
      split_ifs with hi
      · exact h i hi
      · exact Set.mem_univ _
    · rintro ⟨-, h⟩ i hi
      have := h i (hsn i hi)
      simpa [hi] using this
  rw [measure_congr hae, fvd_A_mu_P p hp0 hp1 n B]
  symm
  rw [← Finset.prod_subset (s₁ := s) (fun i hi => Finset.mem_range.2 (hsn i hi))]
  · exact Finset.prod_congr rfl fun i hi => by simp only [B, hi, ite_true]
  · intro i _ hi
    simp only [B, hi, ite_false, measure_univ]

end FV
