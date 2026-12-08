import FV.CompletionLowerStages
import FV.CompletionLowerScale

/-!
# FV result 31: Proposition `lc-lower` (tex l.3240-3345)

`fve_lc_lower`: for `C > 1` there is `c > 0` (independent of `δ`) such that for `δ ∈ (0,1/2)`,
`n ≥ n₀(δ)`, admissible `l` with `n + l` odd and every history `x` of length `⌊(1−δ)n⌋` in the
box: `c Λ_n(√Δ) μ(S_x) ≤ μ(E_n^l ∩ S_x)`.

Proof (four fresh blocks, `FV/CompletionLower*.lean`):
* stage 1: `GMS.FK2.corner_local_lower` (record-time window lower bound, GSII Prop 4.4(2));
* stages 2, 3: the "elementary support fact" (l.3222-3238), **proved** by summing
  `GMS.FK2.JH_corner_lower` over boxes (`fve_W_G2_lower`, `fve_W_G3_lower`; type swap);
* stage 4: `GMS.FK2.JH_corner_lower`, parity from `Odd (n + l)`;
* concatenation: strong Markov lower bound `fve_W_sm`; deterministic matching
  `fve_W_stageH`, `fve_W_stageC`, `fve_W_A3_det`, `fve_W_final`;
* scale comparison: Potter bounds for `ψ₀` (at `n₁ ≍ Δ`) and `ψ₂` (at `K ≍ L²`).

Deviations: the paper's constants `K₁L, K₂L, aL, H₀L` are replaced by multiples of one unit
`U = ⌊ηL⌋`, `η = min(ε₀/8, 1, κ/100)`, `κ = ε₁⁻¹`; hypothesis `fve_FewF` is not needed (the
history bound `f(x) ≤ C n^ν` is part of the box and record blocks have no flexible orders).
-/

open Sheffield MeasureTheory Set
open GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)
open scoped ENNReal

noncomputable section

namespace FV

set_option maxHeartbeats 4000000 in
theorem fve_lc_lower {p : unitInterval} {ψ₀ : ℝ → ℝ} {ν ξ ε₀ ε₁ : ℝ}
    (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀)
    (hPot0 : fve_Potter ψ₀) (hPot2 : fve_Potter (psi2 p)) (_hF : fve_FewF p ν) :
    fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁ := by
  intro C hC
  obtain ⟨hp0, hp1, hμν, hν2, hνξ, hξ1, hε₀, hε₁⟩ := hpar
  have hμ1 : GMS.coneMu p < 1 := GMS.coneMu_lt_one hp0
  have hμ0 : 0 < GMS.coneMu p := GMS.coneMu_pos hp0
  have hξ0 : 0 < ξ := by linarith
  have hC0 : 0 < C := by linarith
  set μ := GMS.coneMu (p : ℝ) with hμdef
  set κ := 1 / ε₁ with hκ
  have hκ0 : 0 < κ := by positivity
  set η := min (ε₀ / 8) (min 1 (κ / 100)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hη1 : η ≤ ε₀ / 8 := min_le_left _ _
  have hη2 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ κ / 100 := (min_le_right _ _).trans (min_le_right _ _)
  have hηsq : η ^ 2 ≤ κ / 100 := by nlinarith only [hη0, hη2, hη3]
  set C1 := 4 * C + 4 * κ / η ^ 2 + 8 * η ^ 2 / κ + 2 with hC1
  have hC1x : 0 ≤ 4 * κ / η ^ 2 := by positivity
  have hC1y : 0 ≤ 8 * η ^ 2 / κ := by positivity
  have hC1a : 4 * C ≤ C1 := by linarith
  have hC1b : 4 * κ / η ^ 2 ≤ C1 := by linarith
  have hC1c : 8 * η ^ 2 / κ ≤ C1 := by linarith
  obtain ⟨c₂, hc₂, m₀, hcorner⟩ := corner_local_lower hP.SC hP.LC hP.HJ hP.NA hP.Doney hP.Shi
    hP.Shi2 hp0 hp1 hψ.2.2 hP.Sup hP.MU hP.MC hP.ML hP.MS C1 (by linarith)
  obtain ⟨cA, hcA, mA, hG2⟩ := fve_W_G2_lower hP hp0 hp1
  set C3 := 2 * ε₁ / η + 4 with hC3
  obtain ⟨cG3, hcG3, mB, hG3⟩ := fve_W_G3_lower hP hp0 hp1 C3 (by
    have : 0 ≤ 2 * ε₁ / η := by positivity
    linarith)
  set ε4 := η / (ε₁ + 9) with hε4
  have hε40 : 0 < ε4 := by positivity
  set C4 := 8 * (ε₁ + 9) ^ 2 / κ + 3 * κ / (4 * ε₁ ^ 2) + 6 with hC4
  have hC4a : 8 * (ε₁ + 9) ^ 2 / κ ≤ C4 := by
    have : 0 ≤ 3 * κ / (4 * ε₁ ^ 2) := by positivity
    linarith
  have hC4b : 3 * κ / (4 * ε₁ ^ 2) ≤ C4 := by
    have : 0 ≤ 8 * (ε₁ + 9) ^ 2 / κ := by positivity
    linarith
  have hC4c : 6 ≤ C4 := by
    have : 0 ≤ 8 * (ε₁ + 9) ^ 2 / κ := by positivity
    have : 0 ≤ 3 * κ / (4 * ε₁ ^ 2) := by positivity
    linarith
  obtain ⟨cC, hcC, mC, h4⟩ := JH_corner_lower hP.SC hP.LC hP.HJ hP.NA hP.Doney hp0 hp1 hP.Sup
    C4 ε4 (by linarith) hε40
  obtain ⟨P0, hP0, t0, hpot0⟩ := hPot0 1 one_pos
  obtain ⟨P2, hP2, t2, hpot2⟩ := hPot2 1 one_pos
  set Q := P2 * (8 / κ + κ / 4) with hQ
  have hQ0 : 0 < Q := by positivity
  set D := (2 * P0) * Q * (8 / κ) ^ (1 + μ) with hD
  have hD0 : 0 < D := by positivity
  set c := cC * cG3 * cA * c₂ / ((ε₁ + 9) ^ 3 * D) with hc
  refine ⟨c, by positivity, fun δ hδ0 hδ1 => ?_⟩
  set A := 4 * C + 2 * C / ε₀ + 7 / C + κ + 1 with hA
  have hA0 : 0 ≤ 2 * C / ε₀ := by positivity
  have hA1 : 0 ≤ 7 / C := by positivity
  have hAC : 4 * C ≤ A := by linarith
  have hAε : 2 * C / ε₀ ≤ A := by linarith
  have hA7 : 7 / C ≤ A := by linarith
  have hAκ : κ ≤ A ^ 2 := by
    have hAk : κ + 1 ≤ A := by linarith
    nlinarith only [hAk, hκ0]
  set N : ℝ := ((m₀ + mA + mB + mC + t0 + t2 + 2 : ℕ) : ℝ) with hN
  have hN1 : (2 : ℝ) ≤ N := by
    have : 2 ≤ m₀ + mA + mB + mC + t0 + t2 + 2 := by omega
    simp only [hN]; exact_mod_cast this
  set L₀ : ℝ := 2 / η * N + (16 + 8 * N) / κ + 2 * N + 1 with hL₀
  obtain ⟨n₀, hn₀⟩ := fve_W_ev (ν := ν) hξ0 hξ1 (by linarith) L₀ C η (A ^ 2) δ hη0 hδ0 hC0.le
  refine ⟨n₀, fun n hn l hl hodd x hxlen hbox => ?_⟩
  obtain ⟨hn1, hLL, hCn, hAL⟩ := hn₀ n hn
  obtain ⟨hxB, hh1r, hh2r, hc1r, hc2r, hfr⟩ := hbox
  obtain ⟨hl1, hl2⟩ := hl

  -- the scale `L` and the units
  set L := fve_L ξ n with hLdef
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hL₀a : 2 / η * N ≤ L₀ := by
    have : 0 ≤ (16 + 8 * N) / κ := by positivity
    linarith
  have hL₀b : (16 + 8 * N) / κ ≤ L₀ := by
    have : 0 ≤ 2 / η * N := by positivity
    linarith
  have hL₀c : 2 * N + 1 ≤ L₀ := by
    have : 0 ≤ 2 / η * N := by positivity
    have : 0 ≤ (16 + 8 * N) / κ := by positivity
    linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hηL : 2 * N ≤ η * L := by
    have : η * (2 / η * N) = 2 * N := by field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left (hL₀a.trans hLL) hη0.le
  have hκL : 16 + 8 * N ≤ κ * L := by
    have : κ * ((16 + 8 * N) / κ) = 16 + 8 * N := by field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left (hL₀b.trans hLL) hκ0.le
  have hLsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL1]
  set U := ⌊η * (L : ℝ)⌋₊ with hUdef
  have hU1 : (U : ℝ) ≤ η * L := Nat.floor_le (by positivity)
  have hU2 : η * L < U + 1 := Nat.lt_floor_add_one _
  have hUh : η * L / 2 ≤ U := by linarith
  have hUN : N ≤ U := by linarith
  have hUL : (U : ℝ) ≤ L := hU1.trans (mul_le_of_le_one_left hL0.le hη2)
  have hNnat : ∀ k : ℕ, k ≤ m₀ + mA + mB + mC + t0 + t2 + 2 → (k : ℝ) ≤ N := fun k hk => by
    simp only [hN]; exact_mod_cast hk
  have hUnat : m₀ + mA + mB + mC + t0 + t2 + 2 ≤ U := by
    have : ((m₀ + mA + mB + mC + t0 + t2 + 2 : ℕ) : ℝ) ≤ U := hUN
    exact_mod_cast this
  have hU : 1 ≤ U := by omega
  set K := ⌊κ * (L : ℝ) ^ 2 / 4⌋₊ with hKdef
  have hK1 : (K : ℝ) ≤ κ * L ^ 2 / 4 := Nat.floor_le (by positivity)
  have hK2 : κ * L ^ 2 / 4 < K + 1 := Nat.lt_floor_add_one _
  have hκL2 : 16 + 8 * N ≤ κ * L ^ 2 := hκL.trans (mul_le_mul_of_nonneg_left hLsq hκ0.le)
  have hκL2pos : 0 ≤ κ * L ^ 2 := mul_nonneg hκ0.le (sq_nonneg _)
  have hK8 : κ * L ^ 2 / 8 ≤ K := by linarith
  have hKN : N ≤ K := by linarith
  set Hs := fve_H ξ ε₁ n with hHsdef
  have hHs1 : ε₁ * L ≤ Hs := Nat.le_ceil _
  have hHs2 : (Hs : ℝ) < ε₁ * L + 1 := Nat.ceil_lt_add_one (by positivity)
  -- the macroscopic scale `s = √(δn)`
  set s := √(δ * n) with hsdef
  have hδn : 0 ≤ δ * n := by positivity
  have hs2 : s ^ 2 = δ * n := Real.sq_sqrt hδn
  have hA1' : (1 : ℝ) ≤ A := by linarith
  have hs : A * L ≤ s := (Real.le_sqrt (by positivity) hδn).2 (by rw [mul_pow]; exact hAL)
  have hκL2' : κ * L ^ 2 ≤ δ * n := (mul_le_mul_of_nonneg_right hAκ (sq_nonneg _)).trans hAL
  have hs1 : (1 : ℝ) ≤ s := (one_le_mul_of_one_le_of_one_le hA1' hL1).trans hs
  have h1δ : (1 : ℝ) ≤ δ * n := hs2 ▸ one_le_pow₀ hs1
  have hs0 : (0 : ℝ) ≤ s := zero_le_one.trans hs1
  have hsC : 4 * L ≤ s / C := by
    rw [le_div_iff₀ hC0]
    have := mul_le_mul_of_nonneg_right hAC hL0.le
    linarith only [this, hs]
  have hsε : 2 * L / ε₀ ≤ s / C := by
    rw [le_div_iff₀ hC0]
    have : 2 * L / ε₀ * C = 2 * C / ε₀ * L := by ring
    rw [this]; exact (mul_le_mul_of_nonneg_right hAε hL0.le).trans hs
  have hs7 : 7 * L ≤ C * s := by
    have : 7 * L = C * (7 / C * L) := by field_simp
    rw [this]; gcongr; exact (mul_le_mul_of_nonneg_right hA7 hL0.le).trans hs
  -- the time `Δ`
  set m := fve_m δ n with hmdef
  have hm1 : (m : ℝ) ≤ (1 - δ) * n := Nat.floor_le (mul_nonneg (by linarith only [hδ1]) (Nat.cast_nonneg _))
  have hm2 : (1 - δ) * n < m + 1 := Nat.lt_floor_add_one _
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := by linarith only [hm1, hδn]
    exact_mod_cast this
  have hΔr : ((n - m : ℕ) : ℝ) = n - m := by rw [Nat.cast_sub hmn]
  have hΔ1 : δ * n ≤ ((n - m : ℕ) : ℝ) := by rw [hΔr]; linarith
  have hΔ2 : ((n - m : ℕ) : ℝ) ≤ δ * n + 1 := by rw [hΔr]; linarith
  have h3K : 3 * K ≤ n - m := by
    have : ((3 * K : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith only [hK1, hκL2', hΔ1, hκL2pos]
    exact_mod_cast this
  set n1 := n - m - 2 * K with hn1def
  have hn1r : (n1 : ℝ) = ((n - m : ℕ) : ℝ) - 2 * K := by
    rw [hn1def, Nat.cast_sub (by omega)]; push_cast; ring
  have hn1Δ : ((n - m : ℕ) : ℝ) / 2 ≤ n1 := by rw [hn1r]; linarith only [hK1, hκL2', hΔ1]
  have hn1le : (n1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by rw [hn1r]; linarith
  have hn1N : N ≤ n1 := by linarith only [hn1Δ, hKN, hK1, hκL2', hΔ1]
  -- the history
  have hxl : x.length = m := hxlen
  have hhs : s / C ≤ fve_h x := by simpa [hsdef] using hh1r
  have hcs : s / C ≤ fve_c x := by simpa [hsdef] using hc1r
  have hhS : (fve_h x : ℝ) ≤ C * s := by simpa [hsdef] using hh2r
  have hcS : (fve_c x : ℝ) ≤ C * s := by simpa [hsdef] using hc2r
  have hf : fve_f x ≤ U := by
    have : (fve_f x : ℝ) ≤ U := by linarith
    exact_mod_cast this
  have hh : 2 * U + 1 ≤ fve_h x := by
    have : ((2 * U + 1 : ℕ) : ℝ) ≤ fve_h x := by push_cast; linarith
    exact_mod_cast this
  have hl8 : 8 * U ≤ l := by
    have : ((8 * U : ℕ) : ℝ) ≤ l := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have := mul_le_mul_of_nonneg_right hη1 hL0.le
      linarith only [hU1, this, hl1]
    exact_mod_cast this
  have hlε : (l : ℝ) ≤ L / ε₀ := hl2
  have hLε : L / ε₀ ≤ s / C / 2 := by
    have : 2 * L / ε₀ = 2 * (L / ε₀) := by ring
    linarith
  have hlc : l ≤ fve_c x := by
    have : (l : ℝ) ≤ fve_c x := by
      have : 0 ≤ s / C := by positivity
      linarith
    exact_mod_cast this
  set h1 := fve_h x - 2 * U with hh1def
  set c1 := fve_c x - l + 7 * U with hc1def
  have hh1r' : (h1 : ℝ) = fve_h x - 2 * U := by
    rw [hh1def, Nat.cast_sub (by omega)]; push_cast; ring
  have hc1r' : (c1 : ℝ) = fve_c x - l + 7 * U := by
    rw [hc1def, Nat.cast_add, Nat.cast_sub hlc]; push_cast; ring
  have hU0r : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have hl0r : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hh1lo : s / C / 2 ≤ h1 := by rw [hh1r']; linarith only [hhs, hUL, hsC]
  have hc1lo : s / C / 2 ≤ c1 := by rw [hc1r']; linarith only [hcs, hlε, hLε, hU0r]
  have hh1hi : (h1 : ℝ) ≤ C * s := by rw [hh1r']; linarith only [hhS, hU0r]
  have hc1hi : (c1 : ℝ) ≤ 2 * C * s := by rw [hc1r']; linarith only [hcS, hUL, hs7, hl0r]
  have h2L : 2 * L ≤ s / C / 2 := by linarith
  -- square roots
  have hsq1 : √(n1 : ℝ) ≤ 2 * s :=
    (Real.sqrt_le_left (by positivity)).2 (by rw [mul_pow, hs2]; linarith only [hn1le, hΔ2, h1δ])
  have hsq2 : s / 2 ≤ √(n1 : ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by rw [div_pow, hs2]; linarith only [hn1Δ, hΔ1])

  -- stage 1: the window lower bound
  have hCs : 0 < s / C := by positivity
  have hm0U : m₀ ≤ U := by omega
  have hNle : ∀ k : ℕ, k ≤ m₀ + mA + mB + mC + t0 + t2 + 2 → ∀ y : ℝ, N ≤ y → (k : ℝ) ≤ y :=
    fun k hk y hy => (hNnat k hk).trans hy
  have hm0K : m₀ ≤ K := by exact_mod_cast hNle m₀ (by omega) _ hKN
  have hm0n1 : m₀ ≤ n1 := by exact_mod_cast hNle m₀ (by omega) _ hn1N
  have hLN : N ≤ L := by linarith
  have hm0h1 : m₀ ≤ h1 := by
    exact_mod_cast hNle m₀ (by omega) (h1 : ℝ) (by linarith only [hLN, h2L, hh1lo, hL0])
  have hm0c1 : m₀ ≤ c1 := by
    exact_mod_cast hNle m₀ (by omega) (c1 : ℝ) (by linarith only [hLN, h2L, hc1lo, hL0])
  have hKC1 : (K : ℝ) ≤ C1 * (U : ℝ) ^ 2 := by
    have e : 4 * κ / η ^ 2 * (η * L / 2) ^ 2 = κ * L ^ 2 := by field_simp; ring
    have : (η * L / 2) ^ 2 ≤ (U : ℝ) ^ 2 := by gcongr
    calc (K : ℝ) ≤ 4 * κ / η ^ 2 * (η * L / 2) ^ 2 := by rw [e]; linarith
      _ ≤ C1 * (U : ℝ) ^ 2 := by gcongr
  have hUC1 : (U : ℝ) ^ 2 ≤ C1 * K := by
    have e : 8 * η ^ 2 / κ * (κ * L ^ 2 / 8) = (η * L) ^ 2 := by field_simp
    have : (U : ℝ) ^ 2 ≤ (η * L) ^ 2 := by gcongr
    calc (U : ℝ) ^ 2 ≤ 8 * η ^ 2 / κ * (κ * L ^ 2 / 8) := by rw [e]; exact this
      _ ≤ C1 * K := by gcongr
  have hUmin : (U : ℝ) ≤ C1 * ((min h1 c1 : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    have : (U : ℝ) ≤ min (h1 : ℝ) (c1 : ℝ) := le_min (by linarith) (by linarith)
    have h0 : (0 : ℝ) ≤ min (h1 : ℝ) (c1 : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact this.trans (le_mul_of_one_le_left h0 (by linarith only [hC1a, hC]))
  have hC1pos : 0 < C1 := by linarith
  have hsqC1 : √(n1 : ℝ) / C1 ≤ s / C / 2 := by
    rw [div_le_iff₀ hC1pos]
    have : s / C / 2 * C1 ≥ s / C / 2 * (4 * C) := by gcongr
    have e : s / C / 2 * (4 * C) = 2 * s := by field_simp; norm_num
    linarith
  have hC1q : 4 * C * (s / 2) ≤ C1 * √(n1 : ℝ) :=
    mul_le_mul hC1a hsq2 (by positivity) hC1pos.le
  have hCs0 : 0 ≤ C * s := mul_nonneg hC0.le hs0
  have hC1sq : C * s ≤ C1 * √(n1 : ℝ) := by linarith only [hC1q, hCs0]
  have hC1sq' : 2 * C * s ≤ C1 * √(n1 : ℝ) := by linarith only [hC1q, hCs0]
  have hg1 := hcorner n1 K U h1 c1 hm0n1 hm0K hm0U hm0h1 hm0c1 (by omega) hKC1 hUC1 hUmin
    (by linarith) (by linarith) (by linarith) (by linarith)
  -- stages 2, 3
  have hgA := hG2 U (by omega) hU
  have hHsU : ((Hs + 2 * U : ℕ) : ℝ) ≤ C3 * U := by
    push_cast
    have h1' : ε₁ * L ≤ 2 * ε₁ / η * U := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη0]
      have := mul_le_mul_of_nonneg_left hUh hε₁.le
      linarith only [this]
    have : (1 : ℝ) ≤ U := by exact_mod_cast hU
    rw [hC3]; linarith only [h1', hHs2, this]
  have hgB := hG3 U Hs (by omega) hU hHsU

  -- stage 4 and the combinatorial core
  set β4 : ℝ := cC / ((ε₁ + 9) * L) ^ 3 with hβ4
  have hβ40 : 0 < β4 := by positivity
  have hoL : ((Hs + 7 * U + 1 : ℕ) : ℝ) ≤ (ε₁ + 9) * L := by
    push_cast; linarith only [hHs2, hUL, hL1]
  have hε4' : ε4 * ((Hs + 7 * U + 1 : ℕ) : ℝ) ≤ 2 * U := by
    calc ε4 * ((Hs + 7 * U + 1 : ℕ) : ℝ) ≤ ε4 * ((ε₁ + 9) * L) := by gcongr
      _ = η * L := by rw [hε4]; field_simp
      _ ≤ 2 * U := by linarith
  have hH4 : ∀ o k4 : ℕ, ∀ l4 : ℤ, Hs + U + 1 ≤ o → o ≤ Hs + 7 * U + 1 →
      K ≤ k4 → k4 ≤ 3 * K → -((5 * U : ℕ) : ℤ) ≤ l4 → l4 ≤ 0 → Even ((k4 : ℤ) + l4 + o) →
      ENNReal.ofReal β4 ≤
        mu p (EJL o k4 l4 ∩ {Y | (cB (window Y (-(k4 : ℤ)) (-1)) .C : ℝ) ≤ ε4 * o}) := by
    intro o k4 l4 ho1 ho2 hk1 hk2 hl1' hl2' hev
    have hor : ((Hs + U + 1 : ℕ) : ℝ) ≤ o := by exact_mod_cast ho1
    have hor2 : (o : ℝ) ≤ ((Hs + 7 * U + 1 : ℕ) : ℝ) := by exact_mod_cast ho2
    push_cast at hor
    have hoε : ε₁ * L ≤ o := by linarith
    have hoU : (U : ℝ) ≤ o := by linarith
    have ho0 : (0 : ℝ) < o := by linarith
    have hk1r : (K : ℝ) ≤ k4 := by exact_mod_cast hk1
    have hk2r : (k4 : ℝ) ≤ 3 * K := by exact_mod_cast hk2
    have hl1r : -(5 * (U : ℝ)) ≤ (l4 : ℝ) := by
      have : ((-((5 * U : ℕ) : ℤ) : ℤ) : ℝ) ≤ l4 := by exact_mod_cast hl1'
      push_cast at this; linarith
    have hl2r : (l4 : ℝ) ≤ 0 := by exact_mod_cast hl2'
    have hmC : mC ≤ o := by
      have : ((mC : ℕ) : ℝ) ≤ o := (hNle mC (by omega) _ hUN).trans hoU
      exact_mod_cast this
    have hb := h4 o hmC k4 l4 ?_ ?_ ?_ ?_ hev
    · rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      refine le_trans ?_ hb
      rw [hβ4]
      apply div_le_div_of_nonneg_left hcC.le (by positivity)
      have : (o : ℝ) ≤ (ε₁ + 9) * L := hor2.trans hoL
      gcongr
    · rw [div_le_iff₀ (by linarith)]
      have e : κ * L ^ 2 / 8 * (8 * (ε₁ + 9) ^ 2 / κ) = ((ε₁ + 9) * L) ^ 2 := by
        field_simp
      have h1' : (o : ℝ) ^ 2 ≤ ((ε₁ + 9) * L) ^ 2 := by
        have : (o : ℝ) ≤ (ε₁ + 9) * L := hor2.trans hoL
        gcongr
      have h2' : κ * L ^ 2 / 8 * (8 * (ε₁ + 9) ^ 2 / κ) ≤ k4 * C4 := by
        have : 0 ≤ 8 * (ε₁ + 9) ^ 2 / κ := by positivity
        have : κ * L ^ 2 / 8 ≤ k4 := by linarith
        gcongr
      linarith
    · have e : 3 * κ / (4 * ε₁ ^ 2) * (ε₁ * L) ^ 2 = 3 * (κ * L ^ 2 / 4) := by
        field_simp
      have : (ε₁ * L) ^ 2 ≤ (o : ℝ) ^ 2 := by gcongr
      have : 3 * κ / (4 * ε₁ ^ 2) * (ε₁ * L) ^ 2 ≤ C4 * (o : ℝ) ^ 2 := by
        have : 0 ≤ 3 * κ / (4 * ε₁ ^ 2) := by positivity
        calc 3 * κ / (4 * ε₁ ^ 2) * (ε₁ * L) ^ 2 ≤ C4 * (ε₁ * L) ^ 2 := by gcongr
          _ ≤ C4 * (o : ℝ) ^ 2 := by gcongr
      linarith
    · have := mul_le_mul_of_nonneg_right hC4c ho0.le
      linarith only [this, hoU, hl1r]
    · have : 0 ≤ ε4 * (o : ℝ) / 2 := by positivity
      linarith
  have hK6 : 6 * U ^ 2 + 2 ≤ K := by
    have hU2' : (U : ℝ) ^ 2 ≤ (η * L) ^ 2 := by gcongr
    have : ((6 * U ^ 2 + 2 : ℕ) : ℝ) < K + 1 := by
      push_cast
      have : (η * L) ^ 2 ≤ κ / 100 * L ^ 2 := by rw [mul_pow]; gcongr
      linarith only [hU2', this, hK2, hκL2, hN0]
    have : 6 * U ^ 2 + 2 < K + 1 := by exact_mod_cast this
    omega
  have ha' : (3 * K : ℝ) ≤ (L : ℝ) ^ 2 / ε₁ := by
    have : (L : ℝ) ^ 2 / ε₁ = κ * L ^ 2 := by rw [hκ]; ring
    rw [this]; linarith only [hK1, hκL2pos]
  have hcore := fve_W_core p (x := x) (n := n) (l := l) (n1 := n1) (K := K) (U := U) (h1 := h1)
    (c1 := c1) (ξ := ξ) (ε₁ := ε₁) (ε4 := ε4) (ENNReal.ofReal β4) hε₁ hxB hU hf hh rfl hl8 hlc rfl
    hodd (by rw [hxl]; omega) (by omega) hK6 ha' hε4' hε40.le hH4
  have hA3 := fve_W_A3_mu p x n1 K U h1 c1 Hs
  have htot := (mul_le_mul' (le_refl (ENNReal.ofReal β4)) hA3).trans hcore
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) htot
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ40.le] at hreal

  -- the scale comparison
  set sx := (mu p (fve_S x)).toReal with hsx
  have hsx0 : 0 ≤ sx := ENNReal.toReal_nonneg
  have hRHS0 : 0 ≤ (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal := ENNReal.toReal_nonneg
  unfold fve_Lam
  have hΔpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by linarith only [hΔ1, h1δ]
  have hn1pos : (0 : ℝ) < n1 := by linarith
  have hψΔ := hψ.1 ((n - m : ℕ) : ℝ)
  have hrp1 : 0 ≤ ((n - m : ℕ) : ℝ) ^ (-1 - μ) := Real.rpow_nonneg hΔpos.le _
  have hrp2 : 0 ≤ (L : ℝ) ^ (2 * μ - 1) := Real.rpow_nonneg hL0.le _
  by_cases hψ2 : psi2 p ((L : ℝ) ^ 2) ≤ 0
  · have : ψ₀ ((n - m : ℕ) : ℝ) * psi2 p ((L : ℝ) ^ 2) * ((n - m : ℕ) : ℝ) ^ (-1 - μ) *
        (L : ℝ) ^ (2 * μ - 1) ≤ 0 := by
      have h1' : ψ₀ ((n - m : ℕ) : ℝ) * psi2 p ((L : ℝ) ^ 2) ≤ 0 :=
        mul_nonpos_iff.2 (Or.inl ⟨hψΔ.le, hψ2⟩)
      have h2' := mul_nonpos_iff.2 (Or.inr ⟨h1', hrp1⟩)
      exact mul_nonpos_iff.2 (Or.inr ⟨h2', hrp2⟩)
    have hc0 : 0 ≤ c := by positivity
    have := mul_nonpos_iff.2 (Or.inl ⟨hc0, this⟩)
    have := mul_nonpos_iff.2 (Or.inr ⟨this, hsx0⟩)
    linarith
  push Not at hψ2
  have ht0 : t0 ≤ n1 := by exact_mod_cast hNle t0 (by omega) _ hn1N
  have ht2K : t2 ≤ K := by exact_mod_cast hNle t2 (by omega) _ hKN
  have ht2L : t2 ≤ L ^ 2 := by
    have : (t2 : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ) := by push_cast; exact hNle t2 (by omega) _ (by linarith)
    exact_mod_cast this
  have hpotA : ψ₀ ((n - m : ℕ) : ℝ) ≤ 2 * P0 * ψ₀ n1 := by
    have h := (hpot0 n1 (n - m) ht0 (by exact_mod_cast hn1le)).1
    rw [Real.rpow_one] at h
    have hr : ((n - m : ℕ) : ℝ) / n1 ≤ 2 := by rw [div_le_iff₀ hn1pos]; linarith
    have := (hψ.1 (n1 : ℝ)).le
    calc _ ≤ _ := h
      _ ≤ P0 * 2 * ψ₀ n1 := by gcongr
      _ = _ := by ring
  have hpotB : psi2 p ((L : ℝ) ^ 2) ≤ Q * psi2 p K := by
    have hK0 : (0 : ℝ) < K := by linarith
    have hL20 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    rcases le_total K (L ^ 2) with hKL | hKL
    · have h := (hpot2 K (L ^ 2) ht2K hKL).1
      push_cast at h
      rw [Real.rpow_one] at h
      have hr : (L : ℝ) ^ 2 / K ≤ 8 / κ := by
        rw [div_le_iff₀ hK0, div_mul_eq_mul_div, le_div_iff₀ hκ0]; linarith
      have hr0 : 0 ≤ (L : ℝ) ^ 2 / K := by positivity
      have hpos : 0 < psi2 p K := by
        by_contra hc; push Not at hc
        have : P2 * ((L : ℝ) ^ 2 / K) * psi2 p K ≤ 0 :=
          mul_nonpos_iff.2 (Or.inl ⟨by positivity, hc⟩)
        linarith
      calc _ ≤ _ := h
        _ ≤ P2 * (8 / κ + κ / 4) * psi2 p K := by
            gcongr
            have : 0 ≤ κ / 4 := by positivity
            linarith
    · have h := (hpot2 (L ^ 2) K ht2L hKL).2
      push_cast at h
      rw [Real.rpow_one] at h
      have hr : (K : ℝ) / (L : ℝ) ^ 2 ≤ κ / 4 := by
        rw [div_le_iff₀ hL20]; linarith
      have hpos : 0 < psi2 p K := by
        by_contra hc; push Not at hc
        have : P2 * ((K : ℝ) / (L : ℝ) ^ 2) * psi2 p K ≤ 0 :=
          mul_nonpos_iff.2 (Or.inl ⟨by positivity, hc⟩)
        linarith
      calc _ ≤ _ := h
        _ ≤ P2 * (8 / κ + κ / 4) * psi2 p K := by
            gcongr
            have : 0 ≤ 8 / κ := by positivity
            linarith
  have hψ2K : 0 < psi2 p K := by
    by_contra hc; push Not at hc
    have : Q * psi2 p K ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨hQ0.le, hc⟩)
    linarith
  have hsc := fve_W_scale (μ := μ) (κ := κ) (L := L) (K := K) (Δ := ((n - m : ℕ) : ℝ))
    (n1 := n1) (P := 2 * P0) (Q := Q) hμ0 hκ0 hL0 hK8 hn1pos hn1le hψΔ (hψ.1 _).le hψ2.le
    hpotA hpotB
  set Yv := ψ₀ n1 * psi2 p K * (n1 : ℝ) ^ (-1 - μ) * (K : ℝ) ^ (1 + μ) with hYv
  have hY0 : 0 ≤ Yv := by
    have := hψ.1 (n1 : ℝ)
    have : 0 ≤ (n1 : ℝ) ^ (-1 - μ) := Real.rpow_nonneg hn1pos.le _
    have : 0 ≤ (K : ℝ) ^ (1 + μ) := Real.rpow_nonneg (by positivity) _
    positivity
  have hc0 : 0 ≤ c := by positivity
  have heq : c * (D * Yv / (L : ℝ) ^ 3) = β4 * (cG3 * (cA * (c₂ * Yv))) := by
    rw [hc, hβ4]; field_simp
  calc c * (ψ₀ ((n - m : ℕ) : ℝ) * psi2 p ((L : ℝ) ^ 2) * ((n - m : ℕ) : ℝ) ^ (-1 - μ) *
        (L : ℝ) ^ (2 * μ - 1)) * sx ≤ c * (D * Yv / (L : ℝ) ^ 3) * sx := by
        gcongr
    _ = β4 * (cG3 * (cA * (c₂ * Yv * sx))) := by rw [heq]; ring
    _ ≤ β4 * ((mu p (fve_W_G3 U Hs)).toReal * ((mu p (fve_W_G2 U)).toReal *
          ((mu p (tildeE n1 K U h1 c1)).toReal * sx))) := by
        have e1 : c₂ * Yv * sx ≤ (mu p (tildeE n1 K U h1 c1)).toReal * sx :=
          mul_le_mul_of_nonneg_right hg1 hsx0
        have e0 : 0 ≤ c₂ * Yv * sx := by positivity
        have e2 := mul_le_mul hgA e1 e0 ENNReal.toReal_nonneg
        have e3 := mul_le_mul hgB e2 (by positivity) ENNReal.toReal_nonneg
        exact mul_le_mul_of_nonneg_left e3 hβ40.le
    _ ≤ _ := hreal

end FV
