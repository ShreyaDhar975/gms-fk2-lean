import GMSFK2.IHProb
import GMSConeTimes.XAsymp
import GMSConeTimes.AppNBIPath
import GMSConeTimes.KReg

/-!
# `m^{−2} I_m^H → τ` on the coupling (Lemma `prop-I^H-law`, the claim `τ_m → τ`)

Here `τ = inf{t ≥ 0 : U(t) = −1}` (`tauF`), the forward hitting time.
* Lower bound: while `d_H > −m`, `X(1,i)` has fewer than `m` hamburger orders
  (`NOH_lt_of_walk`). So `I_m^H ≥ H_{−m}`, the first time `d_H` reaches `−m`, and
  `m^{−2} H_{−m} → τ` (`hitT_tendsto`).
* Upper bound, the paper's `(eqn-I^H-count)`: `NOH(i) ≥ −d_H(i) − N_F(X(1,i))`
  (`NOH_ge_of_walk`). By `few_F_of_shimura` with exponent `k = 2` and Borel–Cantelli, a.s. for
  every `M, δ > 0` eventually `N_F(X(1,i)) ≤ δ m` on `i ≤ M m²` (`ae_fewF`). Brownian motion
  crosses `−1` immediately after `τ`, so `−d_H` exceeds `(1 + δ) m` before time `(τ + ε) m²`.

The paper concludes "in probability". The Borel–Cantelli form gives a.s. convergence on the
coupling.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-- The forward hitting time `τ = inf{t ≥ 0 : U(t) ≤ −1}`. -/
def tauF {Ω' : Type} (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) (ω : Ω') : ℝ :=
  sInf {s | 0 ≤ s ∧ 1 ≤ -crd .H (ZB B p ω s)}

/-- Above a level, eventually along the lattice. -/
lemma eventually_above {u : ℝ → ℝ} (hu : Continuous u) {a : ℕ → ℕ → ℝ} (ha : UnifApprox a u)
    {s c η : ℝ} (hs : 0 < s) (hη : 0 < η) (hc : c < u s) :
    ∀ᶠ m : ℕ in atTop, ∃ k : ℕ, (k : ℝ) / (m : ℝ) ^ 2 < s + η ∧ c < a m k := by
  set δ := (u s - c) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨η', hη', hηu⟩ := Metric.continuous_iff.1 hu s δ hδpos
  have hsmall : ∀ᶠ m : ℕ in atTop, 1 / (m : ℝ) ^ 2 < min η' η := by
    have ht : Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ 2) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (two_ne_zero)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
      exact this.congr fun m => by simp [Function.comp]
    exact ht.eventually (gt_mem_nhds (lt_min hη' hη))
  filter_upwards [hsmall, ha (s + η) δ hδpos, eventually_gt_atTop 0] with m hm hmA hm0
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  set k := ⌈s * (m : ℝ) ^ 2⌉₊
  have hk1 : s * (m : ℝ) ^ 2 ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < s * (m : ℝ) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hks1 : s ≤ (k : ℝ) / (m : ℝ) ^ 2 := by rw [le_div_iff₀ hm2]; exact hk1
  have hks2 : (k : ℝ) / (m : ℝ) ^ 2 < s + 1 / (m : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hm2, add_mul, one_div, inv_mul_cancel₀ hm2.ne']; exact hk2
  have hdist : dist ((k : ℝ) / (m : ℝ) ^ 2) s < η' := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith [min_le_left η' η]
  have hu1 : c + δ < u ((k : ℝ) / (m : ℝ) ^ 2) := by
    have := hηu _ hdist
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).1
    rw [hδ] at this ⊢; linarith
  have hlt : (k : ℝ) / (m : ℝ) ^ 2 < s + η := by linarith [min_le_right η' η]
  have hkT : (k : ℝ) ≤ (s + η) * (m : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hm2] at hlt; linarith
  have := (abs_lt.1 (hmA k hkT)).1
  exact ⟨k, hlt, by linarith⟩

/-! ### Few flexible orders, almost surely -/

variable {p : unitInterval}

lemma summable_inv_sq_shift (K : ℝ) :
    Summable fun n : ℕ => |K| * (((n + 1 : ℕ) : ℝ)) ^ (-(2 : ℕ) : ℝ) := by
  have h := Real.summable_nat_rpow.2 (show (-(2 : ℕ) : ℝ) < -1 by norm_num)
  exact ((summable_nat_add_iff 1).2 h).mul_left |K|

/-- **Few `F`s, a.s. along the coupling.** -/
theorem ae_fewF (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2) (C : Coupling p)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∀ᵐ ω ∂C.P, ∀ M δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, (i : ℝ) ≤ M * (n : ℝ) ^ 2 →
      (cF (window (C.Xs (n ^ 2) ω) 1 i) : ℝ) ≤ δ * n := by
  set ν := (coneMu' (p : ℝ) + 1 / 2) / 2 with hνdef
  have hμ := KR.coneMu'_lt_half hp0 hp
  have hμ0 : 0 ≤ coneMu' (p : ℝ) := coneMu'_nonneg
  have hν : coneMu' (p : ℝ) < ν := by rw [hνdef]; linarith
  have hν2 : ν < 1 / 2 := by rw [hνdef]; linarith
  have hν0 : 0 ≤ ν := by linarith
  obtain ⟨K, hK⟩ := few_F_of_shimura Shi Shi2 C.B C.hB C.hind p hp0 hp ν hν 2
  set bad : ℕ → Set Seq := fun n =>
    {X | ∃ i ≥ n, (i : ℝ) ^ ν ≤ (window X 1 i).orders.count .flex}
  set s : ℕ → Set C.Ω := fun n => C.Xs ((n + 1) ^ 2) ⁻¹' bad (n + 1)
  have hs : ∑' n, C.P (s n) ≠ ∞ := by
    have hle : ∀ n, C.P (s n) ≤ ENNReal.ofReal (|K| * (((n + 1 : ℕ) : ℝ)) ^ (-(2 : ℕ) : ℝ)) := by
      intro n
      calc C.P (s n) ≤ C.P.map (C.Xs ((n + 1) ^ 2)) (bad (n + 1)) :=
            Measure.le_map_apply (C.hXm _).aemeasurable _
        _ = mu p (bad (n + 1)) := by rw [C.hlaw]
        _ ≤ ENNReal.ofReal (K * (((n + 1 : ℕ) : ℝ)) ^ (-(2 : ℕ) : ℝ)) := hK (n + 1) (by omega)
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self K)
            (by positivity))
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_inv_sq_shift K)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hs] with ω hω' M δ hδ
  -- `c' n^{2ν} ≤ δ n` eventually
  set c' : ℝ := ((⌈M⌉₊ : ℝ) + 1) ^ ν
  have hdecay : ∀ᶠ n : ℕ in atTop, c' * (n : ℝ) ^ (2 * ν - 1) < δ := by
    have ht : Tendsto (fun n : ℕ => c' * (n : ℝ) ^ (2 * ν - 1)) atTop (𝓝 (c' * 0)) := by
      refine tendsto_const_nhds.mul ?_
      have := (tendsto_rpow_neg_atTop (show 0 < 1 - 2 * ν by linarith)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      exact this.congr fun n => by simp [Function.comp]
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds hδ)
  have hω'' : ∀ᶠ n : ℕ in atTop, n ≥ 1 ∧ ω ∉ C.Xs (n ^ 2) ⁻¹' bad n := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hω'
    refine eventually_atTop.2 ⟨N + 1, fun n hn => ⟨by omega, ?_⟩⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hN m (by omega)
  filter_upwards [hω'', hdecay] with n ⟨hn1, hgood⟩ hdec i hi
  simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hgood
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set L : ℕ := max n (⌈M⌉₊ * n ^ 2)
  have hiL : i ≤ L := by
    have : (i : ℝ) ≤ ((⌈M⌉₊ * n ^ 2 : ℕ) : ℝ) := by
      push_cast
      exact le_trans hi (mul_le_mul_of_nonneg_right (Nat.le_ceil M) (by positivity))
    have : i ≤ ⌈M⌉₊ * n ^ 2 := by exact_mod_cast this
    exact le_trans this (le_max_right _ _)
  have h1 : cF (window (C.Xs (n ^ 2) ω) 1 i) ≤ cF (window (C.Xs (n ^ 2) ω) 1 L) :=
    AO.cF_window_mono _ hiL
  have h2 : (cF (window (C.Xs (n ^ 2) ω) 1 L) : ℝ) < (L : ℝ) ^ ν := hgood L (le_max_left _ _)
  have hL : (L : ℝ) ≤ ((⌈M⌉₊ : ℝ) + 1) * (n : ℝ) ^ 2 := by
    have : (L : ℝ) ≤ (n : ℝ) + (⌈M⌉₊ : ℝ) * (n : ℝ) ^ 2 := by
      have : L ≤ n + ⌈M⌉₊ * n ^ 2 := max_le (by omega) (by omega)
      exact_mod_cast this
    have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
    linarith
  have h3 : (L : ℝ) ^ ν ≤ c' * (n : ℝ) ^ (2 * ν) := by
    calc (L : ℝ) ^ ν ≤ (((⌈M⌉₊ : ℝ) + 1) * (n : ℝ) ^ 2) ^ ν :=
          Real.rpow_le_rpow (by positivity) hL hν0
      _ = c' * (n : ℝ) ^ (2 * ν) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hn0.le]
          push_cast; simp only [c']
  have h4 : c' * (n : ℝ) ^ (2 * ν) = (c' * (n : ℝ) ^ (2 * ν - 1)) * n := by
    rw [mul_assoc, ← Real.rpow_add_one hn0.ne']; ring_nf
  have h1' : (cF (window (C.Xs (n ^ 2) ω) 1 i) : ℝ) ≤ cF (window (C.Xs (n ^ 2) ω) 1 L) := by
    exact_mod_cast h1
  have : c' * (n : ℝ) ^ (2 * ν - 1) * n ≤ δ * n := mul_le_mul_of_nonneg_right hdec.le hn0.le
  linarith

/-! ### The convergence -/

/-- **`m^{−2} I_m^H → τ` a.s. on the coupling.** -/
theorem ae_IH_tendsto (hLC : Imported.LevelCross) (Shi : Imported.Shimura43)
    (Shi2 : Imported.Shimura2) (C : Coupling p) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∀ᵐ ω ∂C.P, Tendsto (fun n : ℕ => (IH (C.Xs (n ^ 2) ω) n : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (tauF C.B p ω)) := by
  have hnf : ∀ᵐ ω ∂C.P, ∀ n k, Y (C.Xs n ω) k ≠ .flex := ae_all_iff.2 fun n =>
    ae_of_ae_map (C.hXm n).aemeasurable (by rw [C.hlaw n]; exact ae_noflex p)
  filter_upwards [C.hconv, ae_continuous_ZB C.B C.hB p, hnf, fwd_cross hLC C,
    ae_fewF Shi Shi2 C hp0 hp] with ω hconv hZ hX hτ hF
  obtain ⟨τ, hτ0, hτ1, hτb, hτc⟩ := hτ
  have htau : tauF C.B p ω = τ := by
    refine IsLeast.csInf_eq ⟨⟨hτ0.le, hτ1.ge⟩, fun s hs => ?_⟩
    by_contra hc; push Not at hc
    exact absurd hs.2 (not_le.2 (hτb s hs.1 hc))
  rw [htau]
  set W : ℕ → Seq := fun n => C.Xs (n ^ 2) ω
  have hu : Continuous fun t => -crd .H (ZB C.B p ω t) := (continuous_fst.comp hZ).neg
  have ha := unifApprox_fwd hX hconv
  obtain ⟨hex, hJ⟩ := hitT_tendsto hu hτ0 hτb hτc ha
  -- upper bound with existence
  have hup : ∀ b > τ, ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, n ≤ NOH (W n) k ∧
      (k : ℝ) / (n : ℝ) ^ 2 < b := by
    intro b hb
    obtain ⟨s, ⟨hs1, hs2⟩, hus⟩ := hτc ((b - τ) / 2) (by linarith)
    set δ := (-crd .H (ZB C.B p ω s) - 1) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hev := eventually_above hu ha (s := s) (c := 1 + δ) (η := b - s) (by linarith)
      (by linarith) (by rw [hδ]; linarith)
    filter_upwards [hev, hF b δ hδ0, eventually_ge_atTop 1] with n hn hFn hn1
    obtain ⟨k, hk1, hk2⟩ := hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hm2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hkb : (k : ℝ) ≤ b * (n : ℝ) ^ 2 := by
      have : (k : ℝ) / (n : ℝ) ^ 2 < b := by linarith
      rw [div_lt_iff₀ hm2] at this; linarith
    have hcf := hFn k hkb
    have hd : (1 + δ) * n < -(dB (W n) .H k : ℝ) := by
      simp only [aF] at hk2; rw [lt_div_iff₀ hn0] at hk2; simpa [W] using hk2
    have hge := NOH_ge_of_walk (hX (n ^ 2)) k
    have : (n : ℝ) ≤ (NOH (W n) k : ℝ) := by
      have : ((-dB (W n) .H k - cF (window (W n) 1 k) : ℤ) : ℝ) ≤ ((NOH (W n) k : ℤ) : ℝ) := by
        exact_mod_cast hge
      push_cast at this; nlinarith
    exact ⟨k, by exact_mod_cast this, by linarith⟩
  have hIH : ∀ᶠ n : ℕ in atTop, ∃ i, n ≤ NOH (W n) i := by
    filter_upwards [hup (τ + 1) (by linarith)] with n hn
    obtain ⟨k, hk, -⟩ := hn
    exact ⟨k, hk⟩
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · -- lower bound: `I_n^H ≥ H_{−n}`
    filter_upwards [(tendsto_order.1 hJ).1 b hb, hex, hIH, eventually_ge_atTop 1]
      with n hb' hexn hIHn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hle : hitT (fun k => aF (W n) n k) ≤ IH (W n) n := by
      by_contra hc; push Not at hc
      have := NOH_lt_of_walk (hX (n ^ 2)) (n := n) (i := IH (W n) n) fun j hj => by
        have h1 := (hitT_spec hexn).2 j (lt_of_le_of_lt hj hc)
        simp only [aF] at h1
        rw [div_lt_iff₀ hn0, one_mul] at h1
        have : -(n : ℝ) < (dB (W n) .H j : ℝ) := by linarith
        exact_mod_cast this
      exact absurd (IH_spec hIHn).1 (not_le.2 this)
    calc b < (hitT (fun k => aF (W n) n k) : ℝ) / (n : ℝ) ^ 2 := hb'
      _ ≤ (IH (W n) n : ℝ) / (n : ℝ) ^ 2 := by gcongr
  · filter_upwards [hup b hb] with n hn
    obtain ⟨k, hk, hkb⟩ := hn
    calc (IH (W n) n : ℝ) / (n : ℝ) ^ 2 ≤ (k : ℝ) / (n : ℝ) ^ 2 := by
          gcongr; exact_mod_cast IH_le hk
      _ < b := hkb

end FK2
end GMS
