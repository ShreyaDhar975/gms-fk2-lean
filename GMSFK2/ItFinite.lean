import GMSFK2.ItWalk
import GMSConeTimes.AppFConvB3

/-!
# `Ĩ_m^H < ∞` a.s. (Lemma `prop-I^H-law`, step 2)

* `P(Ĩ_m^H < ∞) = ρ^m` with `ρ = P(Ĩ_1^H < ∞)` (`mu_HI_pow`, from the renewal `EI_succ_iff`).
* Forward coupling: on Sheffield's coupling, `−m^{−1} d_H(k) ≈ −U(k/m²)` uniformly on `k ≤ T m²`
  (`unifApprox_fwd`). `t ↦ −U(t)` is `t ↦ −U'(−t)` for the reflected family `Bs B`
  (`AO.ae_ZB_Bs`), so `Imported.LevelCross` applies to it. Hence a.s. eventually the forward walk
  reaches `−m` before time `(τ + 1) m²`, and then `Ĩ_m^H ≥ 1` (`It_le_of_hit`).
* So `P(Xₘ² ∈ {Ĩ_m < ∞}) = ρ^m → 1`, which forces `ρ = 1` (`mu_HI_one`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.IS (shiftBy DepOn indep_inter)

/-- `{Ĩ_m^H < ∞}`, i.e. `{Ĩ_m^H ≥ 1}` with the junk convention. -/
def HI (m : ℕ) : Set Seq := {X | 1 ≤ It X m}

lemma HI_eq (m : ℕ) : HI m = ⋃ j, EI m j := by
  ext X; simp only [HI, EI, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

lemma disj_EI (m : ℕ) : Pairwise (Function.onFun Disjoint (EI m)) := by
  intro a b hab
  refine Set.disjoint_left.2 fun X ha hb => hab ?_
  rw [← ha.2, ← hb.2]

lemma measurableSet_HI (m : ℕ) : MeasurableSet (HI m) := by
  rw [HI_eq]; exact MeasurableSet.iUnion fun j => (depOn_EI m j).measurableSet

lemma mu_HI (p : unitInterval) (m : ℕ) : mu p (HI m) = ∑' j, qI p m j := by
  rw [HI_eq, measure_iUnion (disj_EI m) fun j => (depOn_EI m j).measurableSet]; rfl

theorem mu_HI_succ (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) :
    mu p (HI (m + 1)) = mu p (HI m) * mu p (HI 1) := by
  have he : HI (m + 1) = ⋃ j, ⋃ a, EI m j ∩ FI j a := by
    ext X
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      obtain ⟨j, -, hj, hf⟩ := (EI_succ_iff X hm (It X (m + 1))).1 ⟨h, rfl⟩
      exact ⟨j, _, hj, hf⟩
    · rintro ⟨j, a, hj, hf⟩
      have ha : 1 ≤ a := by have := hf.1; have := hf.2; omega
      have hj1 : 1 ≤ j := hj.2 ▸ hj.1
      have := (EI_succ_iff X hm (j + a)).2 ⟨j, Finset.mem_Ico.2 ⟨hj1, by omega⟩, hj,
        by rw [show j + a - j = a by omega]; exact hf⟩
      exact this.1
  have hmeas : ∀ j a, MeasurableSet (EI m j ∩ FI j a) := fun j a =>
    (depOn_EI m j).measurableSet.inter (depOn_FI j a).measurableSet
  rw [he, measure_iUnion, mu_HI, mu_HI, ← ENNReal.tsum_mul_right]
  · refine tsum_congr fun j => ?_
    rw [measure_iUnion, ← ENNReal.tsum_mul_left]
    · refine tsum_congr fun a => ?_
      rw [indep_inter p (disjoint_fwd j a) (depOn_EI m j) (depOn_FI _ _), mu_FI]; rfl
    · intro a b hab
      refine Set.disjoint_left.2 fun X ha hb => hab ?_
      have h1 := ha.2.2; have h2 := hb.2.2
      rw [← h1, ← h2]
    · exact fun a => hmeas j a
  · intro a b hab
    refine Set.disjoint_left.2 fun X ha hb => hab ?_
    simp only [Set.mem_iUnion] at ha hb
    obtain ⟨_, h1⟩ := ha; obtain ⟨_, h2⟩ := hb
    rw [← h1.1.2, ← h2.1.2]
  · exact fun j => MeasurableSet.iUnion fun a => hmeas j a

theorem mu_HI_pow (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) :
    mu p (HI m) = mu p (HI 1) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp
    · rw [mu_HI_succ p hpos, ih hpos, pow_succ]

/-! ### The forward walk on the coupling -/

/-- The scaled negated forward walk `−m^{−1} d_H(k)`. -/
def aF (X : Seq) (m k : ℕ) : ℝ := -(dB X .H (k : ℤ) : ℝ) / m

lemma aF_eq {m : ℕ} (hm : 1 ≤ m) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (k : ℕ) :
    aF X m k = -crd .H (Zfull (m ^ 2) X ((k : ℝ) / (m : ℝ) ^ 2)) := by
  have := Zfull_lattice hm hX (k : ℤ) .H
  push_cast at this
  rw [this, aF, neg_div]

/-- **Uniform approximation of the forward walk.** -/
theorem unifApprox_fwd {Xs : ℕ → Seq} (hX : ∀ n k, Y (Xs n) k ≠ .flex) {Z : ℝ → ℝ × ℝ}
    (hconv : TendstoLocallyUniformly (fun n => Zfull n (Xs n)) Z atTop) :
    UnifApprox (fun m k => aF (Xs (m ^ 2)) m k) (fun t => -crd .H (Z t)) := by
  intro T ε hε
  set K : Set ℝ := Icc 0 |T|
  have hK : IsCompact K := isCompact_Icc
  have hU := (tendstoLocallyUniformly_iff_forall_isCompact.1 hconv) K hK
  rw [Metric.tendstoUniformlyOn_iff] at hU
  have hU' : ∀ᶠ m : ℕ in atTop, ∀ x ∈ K, dist (Z x) (Zfull (m ^ 2) (Xs (m ^ 2)) x) < ε :=
    (tendsto_pow_atTop two_ne_zero).eventually (hU ε hε)
  filter_upwards [hU', eventually_ge_atTop 1] with m hmU hm1 k hk
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    positivity
  rw [aF_eq hm1 (hX _) k]
  have hmem : (k : ℝ) / (m : ℝ) ^ 2 ∈ K :=
    ⟨by positivity, by rw [div_le_iff₀ hm2]; nlinarith [le_abs_self T]⟩
  have := lt_of_le_of_lt (abs_crd_sub .H _ _) (hmU _ hmem)
  have e : ∀ a b : ℝ, |-a - -b| = |b - a| := fun a b => by congr 1; ring
  rw [e]; exact this

/-- **Forward level crossing**, from `Imported.LevelCross` for the reflected family. -/
lemma fwd_cross (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) :
    ∀ᵐ ω ∂C.P, ∃ τ > 0, -crd .H (ZB C.B p ω τ) = 1 ∧
      (∀ s, 0 ≤ s → s < τ → -crd .H (ZB C.B p ω s) < 1) ∧
      ∀ ε > 0, ∃ s ∈ Ioo τ (τ + ε), 1 < -crd .H (ZB C.B p ω s) := by
  filter_upwards [hLC C.P (Bs C.B) (hB_s C.hB) (hind_s C.hind) p, AO.ae_ZB_Bs C.B C.hB p]
    with ω hτ hrefl
  have e : ∀ s, ZB (Bs C.B) p ω (-s) = ZB C.B p ω s := fun s => by
    rw [hrefl]; simp [AO.reflZ]
  simp only [e] at hτ
  exact hτ

/-- On the coupling, a.s. eventually `Xₘ² ∈ {Ĩ_m < ∞}`. -/
theorem ae_eventually_HI (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) :
    ∀ᵐ ω ∂C.P, ∀ᶠ m : ℕ in atTop, C.Xs (m ^ 2) ω ∈ HI m := by
  have hnf : ∀ᵐ ω ∂C.P, ∀ n k, Y (C.Xs n ω) k ≠ .flex := ae_all_iff.2 fun n =>
    ae_of_ae_map (C.hXm n).aemeasurable (by rw [C.hlaw n]; exact ae_noflex p)
  filter_upwards [C.hconv, ae_continuous_ZB C.B C.hB p, hnf, fwd_cross hLC C]
    with ω hconv hZ hX hτ
  obtain ⟨τ, hτ0, -, hτb, hτc⟩ := hτ
  have hu : Continuous fun t => -crd .H (ZB C.B p ω t) := (continuous_fst.comp hZ).neg
  obtain ⟨hex, -⟩ := hitT_tendsto hu hτ0 hτb hτc (unifApprox_fwd hX hconv)
  filter_upwards [hex, eventually_ge_atTop 1] with m hm hm1
  obtain ⟨k, hk⟩ := hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hd : dB (C.Xs (m ^ 2) ω) .H (k : ℤ) ≤ -(m : ℤ) := by
    simp only [aF] at hk
    rw [le_div_iff₀ hm0, one_mul] at hk
    have : ((dB (C.Xs (m ^ 2) ω) .H (k : ℤ) : ℤ) : ℝ) ≤ ((-(m : ℤ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have := (It_le_of_hit (hX _) m k hd).1
  rcases this with h | h
  · omega
  · exact h

/-- **`Ĩ_1^H < ∞` a.s.** -/
theorem mu_HI_one (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) :
    mu p (HI 1) = 1 := by
  set ρ := mu p (HI 1)
  have hρ1 : ρ ≤ 1 := prob_le_one
  by_contra hne
  have hlt : ρ < 1 := lt_of_le_of_ne hρ1 hne
  set f : ℕ → C.Ω → ℝ := fun m ω => (HI m).indicator (fun _ => (1 : ℝ)) (C.Xs (m ^ 2) ω)
  have hfm : ∀ m, Measurable (f m) := fun m =>
    (measurable_const.indicator (measurableSet_HI m)).comp (C.hXm _)
  have hint : ∀ m, 1 ≤ m → ∫ ω, f m ω ∂C.P = (ρ ^ m).toReal := by
    intro m hm
    have : ∫ ω, f m ω ∂C.P = ∫ X, (HI m).indicator (fun _ => (1 : ℝ)) X ∂(mu p) := by
      rw [← C.hlaw (m ^ 2)]
      exact (integral_map (C.hXm _).aemeasurable
        (measurable_const.indicator (measurableSet_HI m)).aestronglyMeasurable).symm
    rw [this, show (fun _ : Seq => (1 : ℝ)) = 1 from rfl, integral_indicator_one (measurableSet_HI m), measureReal_def, mu_HI_pow p hm]
  have hlim : Tendsto (fun m => ∫ ω, f m ω ∂C.P) atTop (𝓝 (∫ _ω, (1 : ℝ) ∂C.P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun m => (hfm m).aestronglyMeasurable)
      (integrable_const _) (fun m => ae_of_all _ fun ω => ?_) ?_
    · simp only [f]
      by_cases h : C.Xs (m ^ 2) ω ∈ HI m
      · rw [Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem h]; simp
    · filter_upwards [ae_eventually_HI hLC C] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with m hm
      simp only [f]; rw [Set.indicator_of_mem hm]
  have hρm : Tendsto (fun m : ℕ => (ρ ^ m).toReal) atTop (𝓝 0) := by
    simp_rw [ENNReal.toReal_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg
      ((ENNReal.toReal_lt_toReal (hρ1.trans_lt ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 hlt
        |>.trans_eq ENNReal.toReal_one)
  have hlim' : Tendsto (fun m => ∫ ω, f m ω ∂C.P) atTop (𝓝 0) :=
    hρm.congr' (by filter_upwards [eventually_ge_atTop 1] with m hm; rw [hint m hm])
  have := tendsto_nhds_unique hlim hlim'
  simp at this

/-- **`Ĩ_m^H < ∞` a.s. for every `m`.** -/
theorem mu_HI_all (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) {m : ℕ}
    (hm : 1 ≤ m) : mu p (HI m) = 1 := by
  rw [mu_HI_pow p hm, mu_HI_one hLC C, one_pow]

end FK2
end GMS
