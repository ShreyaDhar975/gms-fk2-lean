import GMSFK2.TimeReg
import GMSFK2.JHLocalReg

/-!
# Lemma `prop-J^H-corner-lower`

For `C > 1`, `ε > 0` there are `c > 0`, `m₀` such that for `m ≥ m₀` and
`(k, l) ∈ [m²/C, C m²] × [-C m, ε m / 2]` with `k + l + m` even,
`P((J_m^H, L_m^H) = (k, l), N_c(X(-J_m^H, -1)) ≤ ε m) ≥ c m^{-3}`
(`N_c` = number of cheeseburgers). The parity condition is necessary (`qJL_parity`) and missing
from the paper's statement.

**Route (differs from the paper's at one point).** Split at `J_{m₁}`, `m₁ = m - m₂`, `m₂ = ⌊δ m⌋`.
* *Right block* (the first `m₁` hamburgers, read from `-1`): with probability `≥ c > 0`,
  `J_{m₁} ∈ [k - 2m₂², k - m₂²]`, `L_{m₁} ∈ [l - m₂, l + m₂]` and `N_c ≤ 3εm/4`. This is a
  Brownian-scale event, obtained from the support theorem (`Imported.BMSupport`) and Sheffield's
  invariance principle (`burger_limit`): a deterministic target path `f` (linear), and closeness of
  the rescaled path to `f` forces the event (`right_of_close`). A compactness cover makes `c`
  uniform in `(k/m², l/m)`.
* *Left block* (the last `m₂` hamburgers): `(J, L) = (k - J_{m₁}, l - L_{m₁})` lies in the fixed
  box `[m₂², 2m₂²] × [-m₂, m₂]`, where `JH_local` gives `P ≥ g₀ m₂^{-3}` and `JH_local_reg` gives
  `sup |X| ≤ A m₂` with conditional probability `≥ 1/2`.
* Cheeseburgers are subadditive (`cB_total_le`): `N_c(total) ≤ 3εm/4 + A m₂ ≤ εm` for
  `δ ≤ ε/(4A)`.

The paper instead takes the left block with `J ≍ δm²` (ratio `k/m² ≍ 1/δ`) and invokes
`prop-J^H-local-reg` "for δ small"; with that lemma's constants (which degrade with the box
parameter `C = 2/δ`), the needed bound `A(2/δ)·δ → 0` does not follow. Putting the left block at its
own natural scale avoids this.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ### Positivity of tubes -/

section tube

variable {T : ℝ}

/-- A `[0,1]`-valued bump around `f`. -/
def bumpF (f : C(Set.Icc (-T) T, ℝ × ℝ)) (r : ℝ) : C(Set.Icc (-T) T, ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun γ => max 0 (min 1 (1 - dist γ f / r)),
      continuous_const.max (continuous_const.min
        (continuous_const.sub ((continuous_id.dist continuous_const).div_const r)))⟩ 1 (by
      intro x y
      simp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_le]
      constructor <;>
      linarith [le_max_left (0 : ℝ) (min 1 (1 - dist x f / r)),
        le_max_left (0 : ℝ) (min 1 (1 - dist y f / r)),
        max_le (zero_le_one) (min_le_left 1 (1 - dist x f / r)),
        max_le (zero_le_one) (min_le_left 1 (1 - dist y f / r))])

lemma bumpF_apply (f : C(Set.Icc (-T) T, ℝ × ℝ)) (r : ℝ) (γ : C(Set.Icc (-T) T, ℝ × ℝ)) :
    bumpF f r γ = max 0 (min 1 (1 - dist γ f / r)) := rfl

lemma bumpF_nonneg (f : C(Set.Icc (-T) T, ℝ × ℝ)) (r : ℝ) (γ : C(Set.Icc (-T) T, ℝ × ℝ)) :
    0 ≤ bumpF f r γ := by rw [bumpF_apply]; exact le_max_left _ _

lemma bumpF_le_ind (f : C(Set.Icc (-T) T, ℝ × ℝ)) {r : ℝ} (hr : 0 < r)
    (γ : C(Set.Icc (-T) T, ℝ × ℝ)) : bumpF f r γ ≤ (Metric.ball f r).indicator 1 γ := by
  rw [bumpF_apply]
  by_cases hγ : γ ∈ Metric.ball f r
  · rw [Set.indicator_of_mem hγ, Pi.one_apply]
    exact max_le zero_le_one (min_le_left _ _)
  · rw [Set.indicator_of_notMem hγ]
    have hd : r ≤ dist γ f := by simpa [Metric.mem_ball] using hγ
    have : 1 - dist γ f / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr]; linarith
    exact max_le le_rfl (le_trans (min_le_right _ _) this)

lemma bumpF_pos (f : C(Set.Icc (-T) T, ℝ × ℝ)) {r : ℝ} (hr : 0 < r)
    {γ : C(Set.Icc (-T) T, ℝ × ℝ)} (hγ : dist γ f < r) : 0 < bumpF f r γ := by
  rw [bumpF_apply]
  refine lt_max_of_lt_right (lt_min one_pos ?_)
  rw [sub_pos, div_lt_one hr]; exact hγ

/-- **Tubes have probability bounded below.** -/
theorem tube_pos (Sup : Imported.BMSupport) (hSC : Imported.SheffieldCoupling) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (hT : 0 < T)
    (f : C(Set.Icc (-T) T, ℝ × ℝ)) (h0 : (0 : ℝ) ∈ Set.Icc (-T) T) (hf0 : f ⟨0, h0⟩ = 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (mu p {X | dist (ZnPath n X T) f < r}).toReal := by
  obtain ⟨Cc⟩ := hSC p hp0 hp1
  set Ψ := bumpF f r
  have hlim := burger_limit p T hT Cc.P Cc.B Cc.hB Cc.hind Ψ
  set I := ∫ ω, Ψ (Zlimit Cc.B p T ω) ∂Cc.P
  have hZ := FS.aemeasurable_ZlimitT (P' := Cc.P) Cc.B Cc.hB p T
  have hIpos : 0 < I := by
    set ν := Cc.P.map (Zlimit Cc.B p T)
    have e : I = ∫ γ, Ψ γ ∂ν := (integral_map hZ Ψ.continuous.aestronglyMeasurable).symm
    rw [e, integral_pos_iff_support_of_nonneg (fun γ => bumpF_nonneg f r γ) (Ψ.integrable ν)]
    have hsub : Metric.ball f r ⊆ Function.support Ψ := fun γ hγ =>
      (bumpF_pos f hr (Metric.mem_ball.1 hγ)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.map_apply_of_aemeasurable hZ Metric.isOpen_ball.measurableSet]
    exact Sup Cc.P Cc.B Cc.hB Cc.hind p hp1 T h0 f hf0 r hr
  refine ⟨I / 2, by positivity, ?_⟩
  filter_upwards [hlim.eventually (lt_mem_nhds (half_lt_self hIpos))] with n hn
  refine hn.le.trans ?_
  have hm := measurable_ZnPath_T n T
  have hS : MeasurableSet ((fun X : Seq => ZnPath n X T) ⁻¹' Metric.ball f r) :=
    hm Metric.isOpen_ball.measurableSet
  have hint : Integrable (fun X => Ψ (ZnPath n X T)) (mu p) :=
    Integrable.of_bound (Ψ.continuous.measurable.comp hm).aestronglyMeasurable 1
      (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (bumpF_nonneg f r _)]
        exact (bumpF_le_ind f hr _).trans (Set.indicator_le_self' (fun _ _ => zero_le_one) _))
  calc ∫ X, Ψ (ZnPath n X T) ∂(mu p)
      ≤ ∫ X, ((fun X : Seq => ZnPath n X T) ⁻¹' Metric.ball f r).indicator 1 X ∂(mu p) := by
        refine integral_mono hint ((integrable_const (1 : ℝ)).indicator hS) fun X => ?_
        have := bumpF_le_ind f hr (ZnPath n X T)
        by_cases hX : X ∈ (fun X : Seq => ZnPath n X T) ⁻¹' Metric.ball f r
        · rw [Set.indicator_of_mem hX]
          rwa [Set.indicator_of_mem (show ZnPath n X T ∈ Metric.ball f r from hX)] at this
        · rw [Set.indicator_of_notMem hX]
          rwa [Set.indicator_of_notMem (show ZnPath n X T ∉ Metric.ball f r from hX)] at this
    _ = (mu p {X | dist (ZnPath n X T) f < r}).toReal := by
        rw [integral_indicator_one hS]; rfl

end tube

/-! ### Lattice values of the rescaled path -/

lemma lattice_close {m : ℕ} (hm : 1 ≤ m) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {T : ℝ}
    {f : C(Set.Icc (-T) T, ℝ × ℝ)} {r : ℝ} (h : dist (ZnPath (m ^ 2) X T) f < r) (j : ℤ)
    (hj : (j : ℝ) / (m : ℝ) ^ 2 ∈ Set.Icc (-T) T) (b : Burger) :
    |(dB X b j : ℝ) / m - crd b (f ⟨_, hj⟩)| < r := by
  have h1 := ContinuousMap.dist_apply_le_dist (f := ZnPath (m ^ 2) X T) (g := f) ⟨_, hj⟩
  rw [Zfull_eq] at h1
  have h2 := abs_crd_sub b (Zfull (m ^ 2) X ((j : ℝ) / (m : ℝ) ^ 2)) (f ⟨_, hj⟩)
  rw [Zfull_lattice hm hX j b] at h2
  exact lt_of_le_of_lt (h2.trans h1) h


/-! ### A linear target path -/

/-- Slope of coordinate `b`. -/
def sB (σ τ : ℝ) : Burger → ℝ
  | .H => σ
  | .C => τ

/-- The target path `t ↦ (σ min(t,0), τ min(t,0))`. -/
def fLin (T σ τ : ℝ) : C(Set.Icc (-T) T, ℝ × ℝ) :=
  ⟨fun t => (σ * min (t : ℝ) 0, τ * min (t : ℝ) 0), by
    refine Continuous.prodMk ?_ ?_ <;>
    exact continuous_const.mul (continuous_subtype_val.min continuous_const)⟩

lemma crd_fLin (T σ τ : ℝ) (b : Burger) (t : Set.Icc (-T) T) :
    crd b (fLin T σ τ t) = sB σ τ b * min (t : ℝ) 0 := by
  cases b <;> rfl

lemma fLin_zero {T : ℝ} (σ τ : ℝ) (h0 : (0 : ℝ) ∈ Set.Icc (-T) T) : fLin T σ τ ⟨0, h0⟩ = 0 := by
  simp [fLin]

/-- Closeness to `fLin` controls the reversed walks. -/
lemma rw_close {m : ℕ} (hm : 1 ≤ m) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {T σ τ r : ℝ}
    (h : dist (ZnPath (m ^ 2) X T) (fLin T σ τ) < r) (b : Burger) (k : ℕ)
    (hk : ((k : ℝ) + 1) ≤ T * (m : ℝ) ^ 2) :
    |(RW X b k : ℝ) - sB σ τ b * k / m| < 2 * r * m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hT : 0 ≤ T := by
    have : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    nlinarith
  have mem : ∀ j : ℤ, j ≤ 0 → ((-j : ℤ) : ℝ) ≤ T * (m : ℝ) ^ 2 →
      (j : ℝ) / (m : ℝ) ^ 2 ∈ Set.Icc (-T) T := by
    intro j hj0 hjT
    have hj0' : (j : ℝ) ≤ 0 := by exact_mod_cast hj0
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hm2]; push_cast at hjT; linarith
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg hj0' hm2.le) hT
  have h1m : ((-(-1 : ℤ) : ℤ) : ℝ) ≤ T * (m : ℝ) ^ 2 := by push_cast; linarith
  have hkm : ((-(-1 - (k : ℤ)) : ℤ) : ℝ) ≤ T * (m : ℝ) ^ 2 := by push_cast; linarith
  have e1 := lattice_close hm hX h (-1) (mem (-1) (by norm_num) h1m) b
  have e2 := lattice_close hm hX h (-1 - (k : ℤ)) (mem _ (by omega) hkm) b
  rw [crd_fLin] at e1 e2
  simp only at e1 e2
  have hmin1 : min (((-1 : ℤ) : ℝ) / (m : ℝ) ^ 2) 0 = ((-1 : ℤ) : ℝ) / (m : ℝ) ^ 2 :=
    min_eq_left (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm2.le)
  have hmin2 : min (((-1 - (k : ℤ) : ℤ) : ℝ) / (m : ℝ) ^ 2) 0 =
      ((-1 - (k : ℤ) : ℤ) : ℝ) / (m : ℝ) ^ 2 :=
    min_eq_left (div_nonpos_of_nonpos_of_nonneg (by push_cast; linarith) hm2.le)
  rw [hmin1] at e1
  rw [hmin2] at e2
  have hRW : (RW X b k : ℝ) = (dB X b (-1) : ℝ) - (dB X b (-1 - (k : ℤ)) : ℝ) := by
    simp only [RW]; push_cast; ring
  have key : (RW X b k : ℝ) / m - sB σ τ b * k / (m : ℝ) ^ 2 =
      ((dB X b (-1) : ℝ) / m - sB σ τ b * (((-1 : ℤ) : ℝ) / (m : ℝ) ^ 2)) -
      ((dB X b (-1 - (k : ℤ)) : ℝ) / m - sB σ τ b * (((-1 - (k : ℤ) : ℤ) : ℝ) / (m : ℝ) ^ 2)) := by
    rw [hRW]; push_cast; ring
  have habs : |(RW X b k : ℝ) / m - sB σ τ b * k / (m : ℝ) ^ 2| < 2 * r := by
    rw [key]
    calc _ ≤ |(dB X b (-1) : ℝ) / m - sB σ τ b * (((-1 : ℤ) : ℝ) / (m : ℝ) ^ 2)| +
          |(dB X b (-1 - (k : ℤ)) : ℝ) / m - sB σ τ b * (((-1 - (k : ℤ) : ℤ) : ℝ) / (m : ℝ) ^ 2)| :=
          abs_sub _ _
      _ < r + r := add_lt_add e1 e2
      _ = 2 * r := by ring
  have e3 : (RW X b k : ℝ) - sB σ τ b * k / m =
      m * ((RW X b k : ℝ) / m - sB σ τ b * k / (m : ℝ) ^ 2) := by
    field_simp
  rw [e3, abs_mul, abs_of_pos hm0]
  calc (m : ℝ) * |(RW X b k : ℝ) / m - sB σ τ b * k / (m : ℝ) ^ 2| < m * (2 * r) :=
        mul_lt_mul_of_pos_left habs hm0
    _ = 2 * r * m := by ring

/-- **The right block from closeness to the target.** -/
theorem right_of_close {m : ℕ} (hm : 1 ≤ m) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    {T σ τ r : ℝ} (hσ : 0 < σ) (h : dist (ZnPath (m ^ 2) X T) (fLin T σ τ) < r)
    {m1 : ℕ} (hm1 : 1 ≤ m1) {K0 : ℕ} (hK0 : ((m1 : ℝ) + 2 * r * m) * m / σ ≤ K0)
    (hK0T : ((K0 : ℝ) + 1) ≤ T * (m : ℝ) ^ 2) :
    1 ≤ JH X m1 ∧ JH X m1 ≤ K0 ∧ ((m1 : ℝ) - 2 * r * m) * m / σ < JH X m1 ∧
      |(LH X m1 : ℝ) - τ * JH X m1 / m| < 2 * r * m ∧
      ∀ i ≤ JH X m1, (RW X .C i : ℝ) < τ * i / m + 2 * r * m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcl : ∀ b k, k ≤ K0 → |(RW X b k : ℝ) - sB σ τ b * k / m| < 2 * r * m := fun b k hk =>
    rw_close hm hX h b k (le_trans (by have : (k : ℝ) ≤ K0 := by exact_mod_cast hk
                                       linarith) hK0T)
  -- reaching level `m1`
  have hK0H := hcl .H K0 le_rfl
  simp only [sB] at hK0H
  have hreach : (m1 : ℝ) ≤ RW X .H K0 := by
    have h1 := (abs_lt.1 hK0H).1
    have h2 : (m1 : ℝ) + 2 * r * m ≤ σ * K0 / m := by
      rw [le_div_iff₀ hm0]
      rw [div_le_iff₀ hσ] at hK0
      linarith
    linarith
  have hreach' : (m1 : ℤ) ≤ RW X .H K0 := by exact_mod_cast hreach
  obtain ⟨i, hi, hfi⟩ := exists_eq_of_unit_steps (RW X .H) (RW_step X .H) K0
    (by rw [RW_zero]; exact_mod_cast Nat.zero_le m1) hreach'
  have hex : ∃ j, RW X .H j = m1 := ⟨i, hfi⟩
  have hJ := JH_eq_hit hX hm1 hex
  have hJs : RW X .H (Nat.find hex) = m1 := Nat.find_spec hex
  have hJi : Nat.find hex ≤ i := Nat.find_min' hex hfi
  rw [← hJ] at hJs hJi
  have hJK : JH X m1 ≤ K0 := hJi.trans hi
  have hJ1 : 1 ≤ JH X m1 := by
    by_contra hc
    have h0 : JH X m1 = 0 := by omega
    rw [h0, RW_zero] at hJs; omega
  refine ⟨hJ1, hJK, ?_, ?_, ?_⟩
  · have h1 := (abs_lt.1 (hcl .H _ hJK)).2
    simp only [sB] at h1
    rw [hJs] at h1
    rw [div_lt_iff₀ hσ]
    have : (m1 : ℝ) - 2 * r * m < σ * (JH X m1 : ℝ) / m := by push_cast at h1; linarith
    rw [lt_div_iff₀ hm0] at this; linarith
  · rw [LH_eq_RW hX hm1 (exists_NH_of_JH hJ1)]
    have := hcl .C _ hJK
    simpa [sB] using this
  · intro i hi
    have := (abs_lt.1 (hcl .C i (hi.trans hJK))).2
    simp only [sB] at this
    linarith


/-! ### Cheeseburgers of a concatenation -/

lemma cB_le_length (r : Reduced) (b : Burger) : cB r b ≤ r.length := by
  unfold cB Reduced.length
  exact (List.count_le_length).trans (Nat.le_add_left _ _)

lemma cB_le_uv_win (X : Seq) {a c d : ℤ} (hac : a ≤ c + 1) (hcd : c ≤ d) (b : Burger) :
    cB (window X (c + 1) d) b ≤ cB (window X a d) b := by
  unfold window
  rw [Sheffield.Proved.segment_append X a c d hac hcd]
  exact cB_le_uv _ _ b

/-- **Subadditivity.** If the right block `X(-j₁,-1)` has at most `a` cheeseburgers and the left
block `X(-k, -j₁-1)` has length at most `b`, then `X(-k,-1)` has at most `a + b`. -/
theorem cB_total_le {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {j1 k : ℕ} (hjk : j1 ≤ k) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : (cB (window X (-(j1 : ℤ)) (-1)) .C : ℝ) ≤ a)
    (hb : ((window X (-(k : ℤ)) (-(j1 : ℤ) - 1)).length : ℝ) ≤ b) :
    (cB (window X (-(k : ℤ)) (-1)) .C : ℝ) ≤ a + b := by
  have key := XA.cB_le_of_walk hX .C (-(k : ℤ)) k (a + b) (by linarith) ?_
  · rwa [show -(k : ℤ) + k - 1 = -1 by ring] at key
  intro i hi
  rw [show -(k : ℤ) + k - 1 = -1 by ring]
  set s : ℤ := -(k : ℤ) + i - 1 with hs
  -- increments ending at `-1`
  have hinc : ∀ t : ℤ, -(j1 : ℤ) - 1 ≤ t → t ≤ -1 →
      ((dB X .C (-1) - dB X .C t : ℤ) : ℝ) ≤ a := by
    intro t ht1 ht2
    have h1 := XA.cB_ge hX .C (t + 1) (-1 - t).toNat
    rw [show t + 1 + ((-1 - t).toNat : ℤ) - 1 = -1 by omega, show t + 1 - 1 = t by ring] at h1
    refine h1.trans (le_trans ?_ ha)
    rcases eq_or_lt_of_le ht1 with he | hlt
    · rw [← he, show -(j1 : ℤ) - 1 + 1 = -(j1 : ℤ) by ring]
    · exact_mod_cast cB_le_uv_win X (a := -(j1 : ℤ)) (c := t) (d := -1) (by omega) ht2 .C
  by_cases hcase : -(j1 : ℤ) - 1 ≤ s
  · exact (hinc s hcase (by omega)).trans (by linarith)
  · push Not at hcase
    have h1 := hinc (-(j1 : ℤ) - 1) le_rfl (by omega)
    have h2 := XA.cB_ge hX .C (s + 1) (-(j1 : ℤ) - 1 - s).toNat
    rw [show s + 1 + ((-(j1 : ℤ) - 1 - s).toNat : ℤ) - 1 = -(j1 : ℤ) - 1 by omega,
      show s + 1 - 1 = s by ring] at h2
    have h3 : (cB (window X (s + 1) (-(j1 : ℤ) - 1)) .C : ℝ) ≤
        cB (window X (-(k : ℤ)) (-(j1 : ℤ) - 1)) .C := by
      rcases eq_or_lt_of_le (show -(k : ℤ) - 1 ≤ s by omega) with he | hlt
      · rw [← he, show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring]
      · exact_mod_cast cB_le_uv_win X (a := -(k : ℤ)) (c := s) (d := -(j1 : ℤ) - 1) (by omega)
          (by omega) .C
    have h4 : (cB (window X (-(k : ℤ)) (-(j1 : ℤ) - 1)) .C : ℝ) ≤ b :=
      le_trans (by exact_mod_cast cB_le_length _ _) hb
    have e : ((dB X .C (-1) - dB X .C s : ℤ) : ℝ) =
        ((dB X .C (-1) - dB X .C (-(j1 : ℤ) - 1) : ℤ) : ℝ) +
        ((dB X .C (-(j1 : ℤ) - 1) - dB X .C s : ℤ) : ℝ) := by push_cast; ring
    rw [e]
    linarith

/-! ### Combining the blocks -/

lemma depOn_cBle (j : ℕ) (a : ℝ) :
    DepOn (Finset.Icc (-(j : ℤ)) (-1)) {X | (cB (window X (-(j : ℤ)) (-1)) .C : ℝ) ≤ a} := by
  intro X X' h
  show _ ≤ a ↔ _ ≤ a
  rw [window_congr_Icc h]

lemma depOn_lenle (k : ℕ) (b : ℝ) :
    DepOn (Finset.Icc (-(k : ℤ)) (-1))
      {X | ∀ j ∈ Finset.Icc 1 k, ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ b} := by
  have key : ∀ X X' : Seq, (∀ i ∈ Finset.Icc (-(k : ℤ)) (-1), X i = X' i) →
      (∀ j ∈ Finset.Icc 1 k, ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ b) →
      ∀ j ∈ Finset.Icc 1 k, ((window X' (-(j : ℤ)) (-1)).length : ℝ) ≤ b := by
    intro X X' h hX j hj
    rw [← window_congr_Icc fun t ht => h t (by
      simp only [Finset.mem_Icc] at hj ht ⊢; omega)]
    exact hX j hj
  exact fun X X' h => ⟨key X X' h, key X' X fun i hi => (h i hi).symm⟩

/-- **Block combination (lower bound).** -/
theorem comb_lower (p : unitInterval) {m1 m2 : ℕ} (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2) (k : ℕ) (l : ℤ)
    (S : Finset (ℕ × ℤ)) (hS : ∀ z ∈ S, z.1 < k) {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    ∑ z ∈ S, mu p (EJL m1 z.1 z.2 ∩ {X | (cB (window X (-(z.1 : ℤ)) (-1)) .C : ℝ) ≤ a}) *
        mu p (EJL m2 (k - z.1) (l - z.2) ∩ {X | ∀ j ∈ Finset.Icc 1 (k - z.1),
          ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ b}) ≤
      mu p (EJL (m1 + m2) k l ∩ {X | (cB (window X (-(k : ℤ)) (-1)) .C : ℝ) ≤ a + b}) := by
  set A : ℕ × ℤ → Set Seq := fun z =>
    EJL m1 z.1 z.2 ∩ {X | (cB (window X (-(z.1 : ℤ)) (-1)) .C : ℝ) ≤ a}
  set B : ℕ × ℤ → Set Seq := fun z => EJL m2 (k - z.1) (l - z.2) ∩ {X | ∀ j ∈ Finset.Icc 1 (k - z.1),
      ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ b}
  have hA : ∀ z : ℕ × ℤ, DepOn (Finset.Icc (-(z.1 : ℤ)) (-1)) (A z) := fun z =>
    depOn_inter' (depOn_EJL m1 z.1 z.2) (depOn_cBle z.1 a)
  have hB : ∀ z : ℕ × ℤ, DepOn (Finset.Icc (-((k - z.1 : ℕ) : ℤ)) (-1)) (B z) := fun z =>
    depOn_inter' (depOn_EJL m2 _ _) (depOn_lenle _ b)
  have hprod : ∀ z ∈ S, mu p (A z) * mu p (B z) =
      mu p (A z ∩ shiftBy (-(z.1 : ℤ)) ⁻¹' B z) := by
    intro z _
    rw [indep_inter p (disjoint_blocks z.1 (k - z.1)) (hA z) (depOn_shift_pre z.1 (k - z.1) (hB z)),
      mu_shift_pre p z.1 (hB z)]
  rw [Finset.sum_congr rfl hprod]
  have hdisj : Set.PairwiseDisjoint (↑S : Set (ℕ × ℤ))
      (fun z => A z ∩ shiftBy (-(z.1 : ℤ)) ⁻¹' B z) := by
    intro z _ w _ hzw
    refine Set.disjoint_left.2 fun X hXz hXw => hzw ?_
    have h1 : JH X m1 = z.1 := hXz.1.1.2.1
    have h2 : JH X m1 = w.1 := hXw.1.1.2.1
    have h3 : LH X m1 = z.2 := hXz.1.1.2.2
    have h4 : LH X m1 = w.2 := hXw.1.1.2.2
    exact Prod.ext (h1.symm.trans h2) (h3.symm.trans h4)
  have hmeas : ∀ z ∈ S, MeasurableSet (A z ∩ shiftBy (-(z.1 : ℤ)) ⁻¹' B z) := fun z _ =>
    (hA z).measurableSet.inter (depOn_shift_pre z.1 (k - z.1) (hB z)).measurableSet
  rw [← measure_biUnion_finset hdisj hmeas]
  refine measure_mono_ae ?_
  filter_upwards [ae_noflex p] with X hX
  intro hXm
  simp only [Set.mem_iUnion, exists_prop] at hXm
  obtain ⟨z, hz, ⟨⟨hE1, hc⟩, hE2, hG⟩⟩ := hXm
  have hzk := hS z hz
  have hz1 : 1 ≤ z.1 := hE1.2.1 ▸ hE1.1
  refine ⟨?_, ?_⟩
  · have := (EJL_add_iff hX hm1 m2 hm2 k l).2 ⟨z.1, Finset.mem_Ico.2 ⟨hz1, hzk⟩, z.2, hE1, hE2⟩
    exact this
  · show (cB (window X (-(k : ℤ)) (-1)) .C : ℝ) ≤ a + b
    refine cB_total_le hX hzk.le ha0 hb0 hc ?_
    have := hG (k - z.1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    rw [window_shiftBy, show -((k - z.1 : ℕ) : ℤ) + -(z.1 : ℤ) = -(k : ℤ) by omega,
      show (-1 : ℤ) + -(z.1 : ℤ) = -(z.1 : ℤ) - 1 by ring] at this
    exact this


/-! ### The right block near a target point -/

section main
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

/-- The right-block event. -/
def RightEv (δ ε : ℝ) (m k : ℕ) (l : ℤ) : Set Seq :=
  {X | 1 ≤ JH X (m - ⌊δ * m⌋₊) ∧
    k ≤ JH X (m - ⌊δ * m⌋₊) + 2 * ⌊δ * m⌋₊ ^ 2 ∧ JH X (m - ⌊δ * m⌋₊) + ⌊δ * m⌋₊ ^ 2 ≤ k ∧
    |(LH X (m - ⌊δ * m⌋₊) : ℝ) - l| ≤ ⌊δ * m⌋₊ ∧
    (cB (window X (-(JH X (m - ⌊δ * m⌋₊) : ℤ)) (-1)) .C : ℝ) ≤ 3 * ε * m / 4}

set_option maxHeartbeats 4000000 in
include hSC hp0 hp1 in
theorem point_good (Sup : Imported.BMSupport) {C ε δ : ℝ} (hC : 1 < C) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hδC : δ * C ^ 2 ≤ 1 / 10) {x0 y0 : ℝ}
    (hx1 : 1 / C ≤ x0) (hx2 : x0 ≤ C) (hy1 : -C ≤ y0) (hy2 : y0 ≤ ε / 2) (hyC : y0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (k : ℕ) (l : ℤ),
      |(k : ℝ) / (m : ℝ) ^ 2 - x0| < δ ^ 2 / 20 → |(l : ℝ) / m - y0| < δ ^ 2 / 20 →
      ENNReal.ofReal c ≤ mu p (RightEv δ ε m k l) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = δ ^ 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; positivity
  have hηδ : η ≤ δ / 10 := by rw [hηdef]; nlinarith
  have hηC : η * C ^ 2 ≤ δ / 10 := by rw [hηdef]; nlinarith
  have hC2 : C ≤ C ^ 2 := by nlinarith
  have hηC1 : η * C ≤ δ / 10 := by linarith [mul_le_mul_of_nonneg_left hC2 hη0.le]
  have hx0 : 0 < x0 := lt_of_lt_of_le (by positivity) hx1
  have hx0C : 1 ≤ x0 * C := by rw [div_le_iff₀ hC0] at hx1; linarith
  have hηx0 : η ≤ x0 / 100 :=
    le_of_mul_le_mul_right (show η * C ≤ x0 / 100 * C by linarith) hC0
  -- `5η/4 ≤ x0/2`
  have hηx : 5 * η / 4 ≤ x0 / 2 := by linarith
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = x0 - 5 * η / 4 := ⟨_, rfl⟩
  have ht1 : x0 / 2 ≤ t := by rw [htdef]; linarith
  have ht0 : 0 < t := by linarith
  have htC : t ≤ C := by rw [htdef]; linarith
  have htC' : 1 ≤ 2 * C * t := by linarith [mul_le_mul_of_nonneg_left ht1 hC0.le]
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (1 - δ) / t := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσdef]; exact div_pos (by linarith) ht0
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = y0 / t := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (η / (50 * C)) (min (δ / 40) (ε / 32)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hrdef]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr1 : r ≤ η / (50 * C) := by rw [hrdef]; exact min_le_left _ _
  have hr2 : r ≤ δ / 40 := by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ ε / 32 := by rw [hrdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  set T := C + 1 with hTdef
  have hT : 0 < T := by linarith
  have h0T : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc, hev⟩ := tube_pos Sup hSC hp0 hp1 hT (fLin T σ τ) h0T (fLin_zero σ τ h0T) hr0
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨c, hc, max (max N 2) (⌈80 * C / η⌉₊ + 1), fun m hm k l hk hl => ?_⟩
  have hmN : N ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2' : 2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hmc : ⌈80 * C / η⌉₊ + 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmbig : 80 * C / η ≤ m := by
    have := Nat.le_ceil (80 * C / η)
    have : (⌈80 * C / η⌉₊ : ℝ) + 1 ≤ m := by exact_mod_cast hmc
    linarith
  have hmη : 80 * C ≤ η * m := by rw [div_le_iff₀ hη0] at hmbig; linarith
  have hinv : 1 / (m : ℝ) ≤ η / (80 * C) := by
    rw [div_le_div_iff₀ hm0 (by positivity)]; linarith
  -- the tube event is contained in the right event
  have hsub : {X | dist (ZnPath (m ^ 2) X T) (fLin T σ τ) < r} ≤ᵐ[mu p] RightEv δ ε m k l := by
    filter_upwards [ae_noflex p] with X hX
    intro hd
    have hd' : dist (ZnPath (m ^ 2) X T) (fLin T σ τ) < r := hd
    set m2 := ⌊δ * m⌋₊ with hm2def
    have hm2a : (m2 : ℝ) ≤ δ * m := Nat.floor_le (by positivity)
    have hm2b : δ * m < (m2 : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1δ : (1 - δ : ℝ) ≠ 0 := by intro h; linarith
    have hm0' : (m : ℝ) ≠ 0 := hm0.ne'
    have ht0' : t ≠ 0 := ht0.ne'
    have hm2m : m2 < m := by
      have : (m2 : ℝ) < m := by linarith [mul_le_mul_of_nonneg_right hδ1 hm0.le]
      exact_mod_cast this
    set m1 := m - m2 with hm1def
    have hm1 : 1 ≤ m1 := by omega
    have hm1r : (m1 : ℝ) = m - m2 := by rw [hm1def]; push_cast [hm2m.le]; ring
    have hm1le : (m1 : ℝ) ≤ (1 - δ) * m + 1 := by rw [hm1r]; linarith
    have hm1ge : (1 - δ) * m ≤ (m1 : ℝ) := by rw [hm1r]; linarith
    set W := ((m1 : ℝ) + 2 * r * m) * m / σ with hWdef
    have hW0 : 0 ≤ W := by positivity
    set K0 := ⌈W⌉₊
    have hK0 : W ≤ K0 := Nat.le_ceil W
    have hK0' : (K0 : ℝ) < W + 1 := Nat.ceil_lt_add_one hW0
    -- `W ≤ (t + η/10) m²`
    have hq : m / σ = m * t / (1 - δ) := by rw [hσdef]; field_simp
    have hsmall : ((1 : ℝ) / m + 2 * r) * t / (1 - δ) ≤ η / 10 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (1 : ℝ) / m + 2 * r ≤ η / (80 * C) + η / (25 * C) := by
        have : 2 * r ≤ η / (25 * C) := by
          rw [show η / (25 * C) = 2 * (η / (50 * C)) by field_simp; ring]; linarith
        linarith
      have h2 : (η / (80 * C) + η / (25 * C)) * C = η * (21 / 400) := by field_simp; ring
      have hpos : 0 ≤ (1 : ℝ) / m + 2 * r := by positivity
      calc ((1 : ℝ) / m + 2 * r) * t ≤ ((1 : ℝ) / m + 2 * r) * C :=
            mul_le_mul_of_nonneg_left htC hpos
        _ ≤ (η / (80 * C) + η / (25 * C)) * C := mul_le_mul_of_nonneg_right h1 hC0.le
        _ = η * (21 / 400) := h2
        _ ≤ η / 10 * (1 - δ) := by linarith [mul_le_mul_of_nonneg_left hδ1 hη0.le]
    have hWle : W ≤ (t + η / 10) * (m : ℝ) ^ 2 := by
      rw [hWdef, mul_div_assoc, hq]
      have e : ((1 - δ) * m + 1 + 2 * r * m) * (m * t / (1 - δ)) =
          t * (m : ℝ) ^ 2 + ((1 : ℝ) / m + 2 * r) * t / (1 - δ) * (m : ℝ) ^ 2 := by
        field_simp; ring
      calc ((m1 : ℝ) + 2 * r * m) * (m * t / (1 - δ))
          ≤ ((1 - δ) * m + 1 + 2 * r * m) * (m * t / (1 - δ)) := by
            apply mul_le_mul_of_nonneg_right (by linarith)
            exact div_nonneg (by positivity) (by linarith)
        _ = t * (m : ℝ) ^ 2 + ((1 : ℝ) / m + 2 * r) * t / (1 - δ) * (m : ℝ) ^ 2 := e
        _ ≤ t * (m : ℝ) ^ 2 + η / 10 * (m : ℝ) ^ 2 := by gcongr
        _ = (t + η / 10) * (m : ℝ) ^ 2 := by ring
    have hηm2 : 80 ≤ η * (m : ℝ) ^ 2 := by
      have h1m : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have h1 := mul_le_mul_of_nonneg_right hmη hm0.le
      have h2 := mul_le_mul_of_nonneg_left h1m (show (0:ℝ) ≤ 80 * C by positivity)
      linarith
    have hK0T : (K0 : ℝ) + 1 ≤ T * (m : ℝ) ^ 2 := by
      have : t + η / 10 ≤ C := by rw [htdef]; linarith
      have hm2r : (2 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm2'
        nlinarith
      have := mul_le_mul_of_nonneg_right this (sq_nonneg (m : ℝ))
      rw [hTdef]; linarith
    obtain ⟨hJ1, hJK, hJlow, hL, hRWC⟩ := right_of_close (by omega) hX hσ hd' hm1 hK0 hK0T
    set J := JH X m1 with hJdef
    have hJup : (J : ℝ) ≤ (t + η / 10) * (m : ℝ) ^ 2 + 1 := by
      have : (J : ℝ) ≤ K0 := by exact_mod_cast hJK
      linarith
    have hJlo : (t - η / 20) * (m : ℝ) ^ 2 < J := by
      refine lt_of_le_of_lt ?_ hJlow
      rw [mul_div_assoc, hq]
      have h2r : 2 * r * t / (1 - δ) ≤ η / 20 := by
        rw [div_le_iff₀ (by linarith)]
        have : 2 * r * t ≤ 2 * (η / (50 * C)) * C := by
          have := mul_le_mul hr1 htC ht0.le (by positivity)
          linarith
        have e : 2 * (η / (50 * C)) * C = η / 25 := by field_simp; ring
        linarith [mul_le_mul_of_nonneg_left hδ1 hη0.le]
      have e : ((1 - δ) * m - 2 * r * m) * (m * t / (1 - δ)) =
          t * (m : ℝ) ^ 2 - 2 * r * t / (1 - δ) * (m : ℝ) ^ 2 := by field_simp
      calc (t - η / 20) * (m : ℝ) ^ 2 ≤ t * (m : ℝ) ^ 2 - 2 * r * t / (1 - δ) * (m : ℝ) ^ 2 := by
            linarith [mul_le_mul_of_nonneg_right h2r (sq_nonneg (m : ℝ))]
        _ = ((1 - δ) * m - 2 * r * m) * (m * t / (1 - δ)) := e.symm
        _ ≤ ((m1 : ℝ) - 2 * r * m) * (m * t / (1 - δ)) := by
            apply mul_le_mul_of_nonneg_right (by linarith)
            exact div_nonneg (by positivity) (by linarith)
    -- the box for `k`
    have hkx : |(k : ℝ) - x0 * (m : ℝ) ^ 2| < η / 20 * (m : ℝ) ^ 2 := by
      have hm2p : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      have e : (k : ℝ) - x0 * (m : ℝ) ^ 2 = ((k : ℝ) / (m : ℝ) ^ 2 - x0) * (m : ℝ) ^ 2 := by
        field_simp
      rw [e, abs_mul, abs_of_pos hm2p]
      rw [← hηdef] at hk
      exact mul_lt_mul_of_pos_right hk hm2p
    have hm2sq_le : (m2 : ℝ) ^ 2 ≤ η * (m : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hm2a 2
      rw [hηdef]; linarith
    have hm2sq_ge : 2 * η * (m : ℝ) ^ 2 - 4 * δ * m - 2 ≤ 2 * (m2 : ℝ) ^ 2 := by
      have := pow_lt_pow_left₀ hm2b (by positivity) two_ne_zero
      rw [hηdef]; linarith
    have hδm : 4 * δ * m ≤ η / 2 * (m : ℝ) ^ 2 := by
      have h1 : 8 * δ ≤ η * m := by linarith
      linarith [mul_le_mul_of_nonneg_right h1 hm0.le]
    have hbox1 : k ≤ J + 2 * m2 ^ 2 := by
      have : (k : ℝ) ≤ J + 2 * (m2 : ℝ) ^ 2 := by
        have := (abs_lt.1 hkx).2
        rw [htdef] at hJlo
        linarith
      exact_mod_cast this
    have hbox2 : J + m2 ^ 2 ≤ k := by
      have : (J : ℝ) + (m2 : ℝ) ^ 2 ≤ k := by
        have := (abs_lt.1 hkx).1
        rw [htdef] at hJup
        linarith
      exact_mod_cast this
    -- `L`
    have hJt : |(J : ℝ) - t * (m : ℝ) ^ 2| ≤ η / 5 * (m : ℝ) ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hy0t : |y0| / t ≤ 2 * C ^ 2 := by
      rw [div_le_iff₀ ht0]
      have : |y0| ≤ C := by
        rw [abs_le]; constructor <;> linarith
      linarith [mul_le_mul_of_nonneg_left htC' hC0.le]
    have hτJ : |τ * J / m - y0 * m| ≤ δ / 25 * m := by
      have e : τ * J / m - y0 * m = (y0 / t) * ((J : ℝ) - t * (m : ℝ) ^ 2) / m := by
        rw [hτdef]; field_simp
      rw [e, abs_div, abs_mul, abs_div, abs_of_pos hm0, abs_of_pos ht0, div_le_iff₀ hm0]
      calc |y0| / t * |(J : ℝ) - t * (m : ℝ) ^ 2| ≤ 2 * C ^ 2 * (η / 5 * (m : ℝ) ^ 2) :=
            mul_le_mul hy0t hJt (abs_nonneg _) (by positivity)
        _ = 2 / 5 * (η * C ^ 2) * (m : ℝ) ^ 2 := by ring
        _ ≤ 2 / 5 * (δ / 10) * (m : ℝ) ^ 2 := by gcongr
        _ ≤ δ / 25 * m * m := by linarith
    have hlm : |(l : ℝ) - y0 * m| ≤ δ / 200 * m := by
      have e : (l : ℝ) - y0 * m = ((l : ℝ) / m - y0) * m := by field_simp
      rw [e, abs_mul, abs_of_pos hm0]
      rw [← hηdef] at hl
      have : η / 20 ≤ δ / 200 := by linarith
      linarith [mul_le_mul_of_nonneg_right hl.le hm0.le, mul_le_mul_of_nonneg_right this hm0.le]
    have hLl : |(LH X m1 : ℝ) - l| ≤ m2 := by
      have h1 : |(LH X m1 : ℝ) - l| ≤ |(LH X m1 : ℝ) - τ * J / m| + |τ * J / m - y0 * m| +
          |(l : ℝ) - y0 * m| := by
        have := abs_sub_le (LH X m1 : ℝ) (τ * J / m) l
        have := abs_sub_le (τ * J / m) (y0 * m) l
        rw [abs_sub_comm (y0 * m) l] at this
        linarith
      have hmδ : 10 ≤ δ * m := by
        have h0 : 80 * C ≤ δ ^ 2 * m := hηdef ▸ hmη
        have := mul_le_mul_of_nonneg_right hδ1 (show (0:ℝ) ≤ δ * m by positivity)
        linarith
      have h2 : 2 * r * m ≤ δ / 20 * m := by linarith [mul_le_mul_of_nonneg_right hr2 hm0.le]
      linarith
    -- cheeseburgers
    have hcap : (cB (window X (-(J : ℤ)) (-1)) .C : ℝ) ≤ 3 * ε * m / 4 := by
      have hmax : ∀ i ≤ J, (RW X .C i : ℝ) < 3 * ε * m / 4 := by
        intro i hi
        have h1 := hRWC i hi
        have hi' : (i : ℝ) ≤ J := by exact_mod_cast hi
        have h2 : τ * i / m ≤ ε / 2 * (51 / 50) * m := by
          rcases le_or_gt τ 0 with hτ | hτ
          · have : τ * i / m ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hτ (by positivity)) hm0.le
            have : 0 ≤ ε / 2 * (51 / 50) * m := by positivity
            linarith
          · have hy0p : 0 < y0 := by
              rw [hτdef] at hτ; exact (div_pos_iff_of_pos_right ht0).1 hτ
            have e : τ * i / m = y0 * ((i : ℝ) / (t * m)) := by rw [hτdef]; field_simp
            rw [e]
            have hJr : (J : ℝ) / (t * m) ≤ (51 / 50) * m := by
              rw [div_le_iff₀ (by positivity)]
              have : η / 5 * (m : ℝ) ^ 2 ≤ 1 / 50 * t * (m : ℝ) ^ 2 := by
                have : η * 10 ≤ t := by linarith
                linarith [mul_le_mul_of_nonneg_right this (sq_nonneg (m : ℝ))]
              linarith [(abs_le.1 hJt).2]
            have hir : (i : ℝ) / (t * m) ≤ (J : ℝ) / (t * m) :=
              div_le_div_of_nonneg_right hi' (by positivity)
            calc y0 * ((i : ℝ) / (t * m)) ≤ ε / 2 * ((51 / 50) * m) :=
                  mul_le_mul hy2 (hir.trans hJr) (by positivity) (by positivity)
              _ = ε / 2 * (51 / 50) * m := by ring
        have h3 : 2 * r * m ≤ ε / 16 * m := by linarith [mul_le_mul_of_nonneg_right hr3 hm0.le]
        linarith [mul_pos hε hm0]
      have hfl : 0 ≤ ⌊3 * ε * m / 4⌋ := Int.floor_nonneg.2 (by positivity)
      have := cB_le_of_RW hX .C J ⌊3 * ε * m / 4⌋ hfl fun i hi =>
        Int.le_floor.2 (le_of_lt (by exact_mod_cast hmax i hi))
      have h4 : ((⌊3 * ε * m / 4⌋ : ℤ) : ℝ) ≤ 3 * ε * m / 4 := Int.floor_le _
      have : (cB (window X (-(J : ℤ)) (-1)) .C : ℝ) ≤ ((⌊3 * ε * m / 4⌋ : ℤ) : ℝ) := by
        exact_mod_cast this
      linarith
    exact ⟨hJ1, hbox1, hbox2, hLl, hcap⟩
  calc ENNReal.ofReal c ≤ ENNReal.ofReal (mu p {X | dist (ZnPath (m ^ 2) X T) (fLin T σ τ) < r}).toReal :=
        ENNReal.ofReal_le_ofReal (hN (m ^ 2) (le_trans hmN (Nat.le_self_pow (by norm_num) m)))
    _ = mu p {X | dist (ZnPath (m ^ 2) X T) (fLin T σ τ) < r} := ENNReal.ofReal_toReal (measure_ne_top _ _)
    _ ≤ mu p (RightEv δ ε m k l) := measure_mono_ae hsub

include hSC hLC hHJ hDoney hp0 hp1 in
/-- Local lower bound `P((J_m, L_m) = (k, l)) ≥ g₀ m^{-3}` on boxes, under parity. -/
theorem JH_local_lower (C : ℝ) (hC : 1 < C) :
    ∃ g0 : ℝ, 0 < g0 ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ (k : ℕ) (l : ℤ),
      (m : ℝ) ^ 2 / C ≤ k → (k : ℝ) ≤ C * (m : ℝ) ^ 2 → |(l : ℝ)| ≤ C * m →
      Even ((k : ℤ) + l + m) → g0 / (m : ℝ) ^ 3 ≤ (mu p (EJL m k l)).toReal := by
  set g0 := AJL p / C ^ 2 * exp (-(a1JL p + a2JL p * (C + cJL p) ^ 2) * C) with hg0
  have hg0p : 0 < g0 := by have := A_pos hp0 hp1; positivity
  have hC0 : 0 < C := by linarith
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (JH_local hSC hLC hHJ hDoney hp0 hp1 g0 hg0p)
  refine ⟨g0, hg0p, max m0 1, fun m hm k l hk1 hk2 hl hpar => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm1
  have hloc := hm0 m (le_trans (le_max_left _ _) hm) k l
  have hg : g0 ≤ gJL p ((k : ℝ) / (m : ℝ) ^ 2, (l : ℝ) / m) := by
    apply gJL_lower hp0 hp1 hC.le
    · rw [le_div_iff₀ (by positivity)]
      calc 1 / C * (m : ℝ) ^ 2 = (m : ℝ) ^ 2 / C := by ring
        _ ≤ (k : ℝ) := hk1
    · rw [div_le_iff₀ (by positivity)]; exact hk2
    · rw [abs_div, Nat.abs_cast, div_le_iff₀ hm0']; exact hl
  rw [if_pos hpar] at hloc
  rw [div_le_iff₀ (by positivity)]
  have := (abs_lt.1 hloc).1
  show g0 ≤ (mu p {X | 1 ≤ JH X m ∧ JH X m = k ∧ LH X m = l}).toReal * (m : ℝ) ^ 3
  linarith

end main

/-- A compactness cover: pointwise-good constants become uniform. -/
lemma finite_good {K : Set (ℝ × ℝ)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ)
    (Q : ℝ × ℝ → ℝ → ℕ → Prop) (hQ : ∀ z ∈ K, ∃ c > 0, ∃ M, Q z c M)
    (hmono : ∀ z c c' M M', c' ≤ c → M ≤ M' → Q z c M → Q z c' M') :
    ∃ c > 0, ∃ M, ∀ w ∈ K, ∃ z, dist w z < ρ ∧ Q z c M := by
  classical
  choose! c hc M hM using hQ
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun z => Metric.ball z ρ)
    (fun z _ => Metric.ball_mem_nhds z hρ)
  refine ⟨if h : t.Nonempty then t.inf' h c else 1, ?_, t.sup M, fun w hw => ?_⟩
  · split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 fun z hz => hc z (htK z hz)
    · exact one_pos
  · obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.1 (hcov hw)
    have hne : t.Nonempty := ⟨z, hzt⟩
    refine ⟨z, Metric.mem_ball.1 hwz, hmono z (c z) _ (M z) _ ?_ (Finset.le_sup hzt)
      (hM z (htK z hzt))⟩
    rw [dif_pos hne]; exact Finset.inf'_le c hzt

section main2
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

set_option maxHeartbeats 2000000 in
include hSC hLC hHJ hNA hDoney hp0 hp1 in
theorem corner_aux (Sup : Imported.BMSupport) (C ε : ℝ) (hC : 1 < C) (hε : 0 < ε)
    (hεC : ε / 2 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ (k : ℕ) (l : ℤ),
      (m : ℝ) ^ 2 / C ≤ k → (k : ℝ) ≤ C * (m : ℝ) ^ 2 → -(C * m) ≤ l → (l : ℝ) ≤ ε * m / 2 →
      Even ((k : ℤ) + l + m) →
      c / (m : ℝ) ^ 3 ≤
        (mu p (EJL m k l ∩ {X | (cB (window X (-(k : ℤ)) (-1)) .C : ℝ) ≤ ε * m})).toReal := by
  have hC0 : 0 < C := by linarith
  obtain ⟨A, hA, mA, hmA⟩ := JH_local_reg hSC hLC hHJ hNA hDoney hp0 hp1 2 one_lt_two (1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨g0, hg0, mg, hmg⟩ := JH_local_lower hSC hLC hHJ hDoney hp0 hp1 2 one_lt_two
  set δ := min (1 / 10) (min (1 / (10 * C ^ 2)) (ε / (4 * A))) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 / 10 := min_le_left _ _
  have hδC : δ * C ^ 2 ≤ 1 / 10 := by
    have : δ ≤ 1 / (10 * C ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hδA : δ * A ≤ ε / 4 := by
    have : δ ≤ ε / (4 * A) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hρ : 0 < δ ^ 2 / 20 := by positivity
  set K : Set (ℝ × ℝ) := Set.Icc (1 / C) C ×ˢ Set.Icc (-C) (ε / 2) with hKdef
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨c0, hc0, M0, hcov⟩ := finite_good hK hρ
    (fun z c M => ∀ m : ℕ, M ≤ m → ∀ (k : ℕ) (l : ℤ),
      |(k : ℝ) / (m : ℝ) ^ 2 - z.1| < δ ^ 2 / 20 → |(l : ℝ) / m - z.2| < δ ^ 2 / 20 →
      ENNReal.ofReal c ≤ mu p (RightEv δ ε m k l))
    (fun z hz => point_good hSC hp0 hp1 Sup hC hε hδ0 hδ1 hδC hz.1.1 hz.1.2 hz.2.1 hz.2.2
      (hz.2.2.trans hεC))
    (fun z c c' M M' hcc hMM h m hm k l h1 h2 =>
      (ENNReal.ofReal_le_ofReal hcc).trans (h m (hMM.trans hm) k l h1 h2))
  set mL := max (max mA mg) 1 with hmL
  refine ⟨c0 * g0 / 2, by positivity, max M0 ⌈((mL : ℝ) + 1) / δ⌉₊,
    fun m hm k l hk1 hk2 hl1 hl2 hpar => ?_⟩
  have hmM0 : M0 ≤ m := le_trans (le_max_left _ _) hm
  have hmδ : ((mL : ℝ) + 1) / δ ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hm)
  rw [div_le_iff₀ hδ0] at hmδ
  set m2 := ⌊δ * m⌋₊ with hm2def
  have hm2L : mL ≤ m2 := Nat.le_floor (by linarith)
  have hm2_1 : 1 ≤ m2 := le_trans (le_max_right _ _) hm2L
  have hm2A : mA ≤ m2 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2L
  have hm2g : mg ≤ m2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2L
  have hm0 : (0 : ℝ) < m := by
    have : (1 : ℝ) ≤ mL := by exact_mod_cast (le_max_right _ _ : 1 ≤ mL)
    nlinarith
  have hm2le : (m2 : ℝ) ≤ δ * m := Nat.floor_le (by positivity)
  have hm2r : (1 : ℝ) ≤ m2 := by exact_mod_cast hm2_1
  have hm2m : m2 < m := by
    have : (m2 : ℝ) < m := by linarith [mul_le_mul_of_nonneg_right hδ1 hm0.le]
    exact_mod_cast this
  set m1 := m - m2 with hm1def
  have hm1 : 1 ≤ m1 := by omega
  have hmm : m1 + m2 = m := by omega
  -- the right block
  have hw : ((k : ℝ) / (m : ℝ) ^ 2, (l : ℝ) / m) ∈ K := by
    have hm2p : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hm2p]; calc 1 / C * (m : ℝ) ^ 2 = (m : ℝ) ^ 2 / C := by ring
        _ ≤ (k : ℝ) := hk1
    · rw [div_le_iff₀ hm2p]; exact hk2
    · show -C ≤ (l : ℝ) / m
      rw [le_div_iff₀ hm0]; linarith
    · show (l : ℝ) / m ≤ ε / 2
      rw [div_le_iff₀ hm0]; linarith
  obtain ⟨z0, hwz, hQ⟩ := hcov _ hw
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hwz
  have hR := hQ m hmM0 k l hwz.1 hwz.2
  -- `m₂² ≤ k`
  have hm2k : m2 ^ 2 ≤ k := by
    have h1 : (m2 : ℝ) ^ 2 ≤ δ ^ 2 * (m : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hm2le 2; rw [mul_pow] at this; exact this
    have h2 : δ ^ 2 ≤ 1 / C := by
      rw [le_div_iff₀ hC0]
      have := mul_le_mul_of_nonneg_left (show δ ≤ C by linarith) (show 0 ≤ δ * C by positivity)
      nlinarith
    have h3 : (m2 : ℝ) ^ 2 ≤ k := by
      calc (m2 : ℝ) ^ 2 ≤ δ ^ 2 * (m : ℝ) ^ 2 := h1
        _ ≤ 1 / C * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = (m : ℝ) ^ 2 / C := by ring
        _ ≤ k := hk1
    exact_mod_cast h3
  have hsq1 : 1 ≤ m2 ^ 2 := Nat.one_le_pow _ _ hm2_1
  set S : Finset (ℕ × ℤ) := Finset.Icc (k - 2 * m2 ^ 2) (k - m2 ^ 2) ×ˢ
    Finset.Icc (l - m2) (l + m2) with hSdef
  have hS : ∀ z ∈ S, z.1 < k := by
    intro z hz
    have := (Finset.mem_Icc.1 (Finset.mem_product.1 hz).1).2
    generalize m2 ^ 2 = s at *
    omega
  have ha0 : (0 : ℝ) ≤ 3 * ε * m / 4 := by positivity
  have hb0 : (0 : ℝ) ≤ A * m2 := by positivity
  have hcomb := comb_lower p hm1 hm2_1 k l S hS ha0 hb0
  rw [hmm] at hcomb
  have hab : 3 * ε * m / 4 + A * m2 ≤ ε * m := by
    have h1 := mul_le_mul_of_nonneg_left hm2le hA.le
    have h2 := mul_le_mul_of_nonneg_right hδA hm0.le
    nlinarith
  -- left factor
  set κ := ENNReal.ofReal ((1 - 1 / 2) * (g0 / (m2 : ℝ) ^ 3)) with hκ
  have hRL : ∀ z ∈ S,
      mu p (EJL m1 z.1 z.2 ∩ {X | (cB (window X (-(z.1 : ℤ)) (-1)) .C : ℝ) ≤ 3 * ε * m / 4}) * κ ≤
      mu p (EJL m1 z.1 z.2 ∩ {X | (cB (window X (-(z.1 : ℤ)) (-1)) .C : ℝ) ≤ 3 * ε * m / 4}) *
        mu p (EJL m2 (k - z.1) (l - z.2) ∩ {X | ∀ j ∈ Finset.Icc 1 (k - z.1),
          ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * m2}) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.1 hz
    obtain ⟨hz1a, hz1b⟩ := Finset.mem_Icc.1 hz1
    obtain ⟨hz2a, hz2b⟩ := Finset.mem_Icc.1 hz2
    by_cases hpz : Even ((z.1 : ℤ) + z.2 + m1)
    · gcongr
      have hzk : z.1 ≤ k := (hS z hz).le
      have hk'1 : m2 ^ 2 ≤ k - z.1 := by generalize m2 ^ 2 = s at *; omega
      have hk'2 : k - z.1 ≤ 2 * m2 ^ 2 := by generalize m2 ^ 2 = s at *; omega
      have hk'1r : ((m2 : ℝ)) ^ 2 / 2 ≤ ((k - z.1 : ℕ) : ℝ) := by
        have : ((m2 ^ 2 : ℕ) : ℝ) ≤ ((k - z.1 : ℕ) : ℝ) := by exact_mod_cast hk'1
        push_cast at this; nlinarith
      have hk'2r : ((k - z.1 : ℕ) : ℝ) ≤ 2 * (m2 : ℝ) ^ 2 := by
        have : ((k - z.1 : ℕ) : ℝ) ≤ ((2 * m2 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk'2
        push_cast at this; exact this
      have hl' : |((l - z.2 : ℤ) : ℝ)| ≤ 2 * m2 := by
        rw [abs_le]; push_cast
        have h1 : (l : ℝ) - m2 ≤ z.2 := by exact_mod_cast hz2a
        have h2 : (z.2 : ℝ) ≤ l + m2 := by exact_mod_cast hz2b
        constructor <;> linarith
      have hpar' : Even (((k - z.1 : ℕ) : ℤ) + (l - z.2) + m2) := by
        have e : (((k - z.1 : ℕ) : ℤ) + (l - z.2) + m2) =
            ((k : ℤ) + l + m) - ((z.1 : ℤ) + z.2 + m1) := by
          rw [← hmm]; push_cast [hzk]; ring
        rw [e]; exact Int.even_sub.2 ⟨fun _ => hpz, fun _ => hpar⟩
      have hlow := hmg m2 hm2g (k - z.1) (l - z.2) hk'1r hk'2r hl' hpar'
      have hreg := hmA m2 hm2A (k - z.1) (l - z.2) hk'1r hk'2r hl' hpar'
      rw [hκ, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      calc (1 - 1 / 2) * (g0 / (m2 : ℝ) ^ 3) ≤ (1 - 1 / 2) * (mu p (EJL m2 (k - z.1) (l - z.2))).toReal :=
            mul_le_mul_of_nonneg_left hlow (by norm_num)
        _ ≤ _ := hreg
    · have h0 : mu p (EJL m1 z.1 z.2) = 0 := qJL_parity p hm1 z.1 z.2 hpz
      rw [measure_mono_null Set.inter_subset_left h0, zero_mul, zero_mul]
  -- the right block covers
  have hcovR : RightEv δ ε m k l ⊆ ⋃ z ∈ S,
      (EJL m1 z.1 z.2 ∩ {X | (cB (window X (-(z.1 : ℤ)) (-1)) .C : ℝ) ≤ 3 * ε * m / 4}) := by
    intro X hX
    simp only [RightEv, Set.mem_ofPred_eq] at hX
    rw [← hm2def, ← hm1def] at hX
    obtain ⟨hJ1, hb1, hb2, hL, hc⟩ := hX
    refine Set.mem_iUnion₂.2 ⟨(JH X m1, LH X m1), ?_, ⟨hJ1, rfl, rfl⟩, hc⟩
    refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
    · generalize m2 ^ 2 = s at *; omega
    · generalize m2 ^ 2 = s at *; omega
    · have := (abs_le.1 hL).1
      have : ((l - m2 : ℤ) : ℝ) ≤ (LH X m1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have := (abs_le.1 hL).2
      have : (LH X m1 : ℝ) ≤ ((l + m2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  have hsumR := (measure_mono hcovR).trans (measure_biUnion_finset_le (μ := mu p) S _)
  have hmain : ENNReal.ofReal (c0 * ((1 - 1 / 2) * (g0 / (m2 : ℝ) ^ 3))) ≤
      mu p (EJL m k l ∩ {X | (cB (window X (-(k : ℤ)) (-1)) .C : ℝ) ≤ ε * m}) := by
    calc ENNReal.ofReal (c0 * ((1 - 1 / 2) * (g0 / (m2 : ℝ) ^ 3)))
        = ENNReal.ofReal c0 * κ := ENNReal.ofReal_mul hc0.le
      _ ≤ mu p (RightEv δ ε m k l) * κ := by gcongr
      _ ≤ (∑ z ∈ S, mu p (EJL m1 z.1 z.2 ∩
            {X | (cB (window X (-(z.1 : ℤ)) (-1)) .C : ℝ) ≤ 3 * ε * m / 4})) * κ := by gcongr
      _ = ∑ z ∈ S, mu p (EJL m1 z.1 z.2 ∩
            {X | (cB (window X (-(z.1 : ℤ)) (-1)) .C : ℝ) ≤ 3 * ε * m / 4}) * κ :=
          Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum hRL
      _ ≤ _ := hcomb
      _ ≤ _ := measure_mono (show EJL m k l ∩ {X | (cB (window X (-(k : ℤ)) (-1)) .C : ℝ) ≤
            3 * ε * m / 4 + A * m2} ⊆ EJL m k l ∩ {X | (cB (window X (-(k : ℤ)) (-1)) .C : ℝ) ≤ ε * m}
            from fun X hX => ⟨hX.1, le_trans hX.2 hab⟩)
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at hmain
  refine le_trans ?_ hmain
  have hm2m' : (m2 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm2m.le) 3
  have hm23 : (0 : ℝ) < (m2 : ℝ) ^ 3 := by positivity
  have : g0 / (m : ℝ) ^ 3 ≤ g0 / (m2 : ℝ) ^ 3 := div_le_div_of_nonneg_left hg0.le hm23 hm2m'
  calc c0 * g0 / 2 / (m : ℝ) ^ 3 = c0 * ((1 - 1 / 2) * (g0 / (m : ℝ) ^ 3)) := by ring
    _ ≤ c0 * ((1 - 1 / 2) * (g0 / (m2 : ℝ) ^ 3)) := by gcongr

include hSC hLC hHJ hNA hDoney hp0 hp1 in
/-- **Lemma `prop-J^H-corner-lower`** (with the parity condition, which is necessary). -/
theorem JH_corner_lower (Sup : Imported.BMSupport) (C ε : ℝ) (hC : 1 < C) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ (k : ℕ) (l : ℤ),
      (m : ℝ) ^ 2 / C ≤ k → (k : ℝ) ≤ C * (m : ℝ) ^ 2 → -(C * m) ≤ l → (l : ℝ) ≤ ε * m / 2 →
      Even ((k : ℤ) + l + m) →
      c / (m : ℝ) ^ 3 ≤
        (mu p (EJL m k l ∩ {X | (cB (window X (-(k : ℤ)) (-1)) .C : ℝ) ≤ ε * m})).toReal := by
  have hC0 : 0 < C := by linarith
  obtain ⟨c, hc, m0, h⟩ := corner_aux hSC hLC hHJ hNA hDoney hp0 hp1 Sup (max C (ε / 2)) ε
    (lt_of_lt_of_le hC (le_max_left _ _)) hε (le_max_right _ _)
  refine ⟨c, hc, m0, fun m hm k l hk1 hk2 hl1 hl2 hpar => h m hm k l ?_ ?_ ?_ hl2 hpar⟩
  · exact (div_le_div_of_nonneg_left (sq_nonneg _) hC0 (le_max_left _ _)).trans hk1
  · exact hk2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have : C * (m : ℝ) ≤ max C (ε / 2) * m :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    linarith

end main2


end FK2
end GMS
