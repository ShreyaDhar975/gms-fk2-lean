import FV.CompletionDefs

/-!
# FV result 31 (`prop:lc-lower`): elementary asymptotics in `n`

For `L = ⌊n^{ξ/2}⌋`: eventually `L ≥ L₀`, `C_F n^ν ≤ ηL/2` (as `ν < ξ/2`), and `M L² ≤ δ n`
(as `ξ < 1`).
-/

open Filter Topology

noncomputable section

namespace FV

lemma fve_W_ev {ξ ν : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hν : ν < ξ / 2) (L₀ Cf η M δ : ℝ)
    (hη : 0 < η) (hδ : 0 < δ) (hCf : 0 ≤ Cf) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n ∧ L₀ ≤ (fve_L ξ n : ℝ) ∧
      Cf * (n : ℝ) ^ ν ≤ η * (fve_L ξ n : ℝ) / 2 ∧ M * (fve_L ξ n : ℝ) ^ 2 ≤ δ * n := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (ξ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hnat
  have t2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(ξ / 2 - ν))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp hnat
  have t3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - ξ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp hnat
  have e1 := t1.eventually_ge_atTop (max (L₀ + 1) 2)
  have e2 := t2.eventually (ge_mem_nhds (show (0 : ℝ) < η / (4 * (Cf + 1)) by positivity))
  have e3 := t3.eventually (ge_mem_nhds (show (0 : ℝ) < δ / (|M| + 1) by positivity))
  have e4 := eventually_ge_atTop (1 : ℕ)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (((e1.and e2).and e3).and e4)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn₀ n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h4
  set r := (n : ℝ) ^ (ξ / 2) with hr
  have hr0 : 0 ≤ r := by positivity
  have hL1 : r - 1 < (fve_L ξ n : ℝ) := Nat.sub_one_lt_floor r
  have hL2 : (fve_L ξ n : ℝ) ≤ r := Nat.floor_le hr0
  have hL0 : (0 : ℝ) ≤ fve_L ξ n := Nat.cast_nonneg _
  have hr2 : 2 ≤ r := le_trans (le_max_right _ _) h1
  refine ⟨h4, by linarith [le_max_left (L₀ + 1) 2], ?_, ?_⟩
  · have e : (n : ℝ) ^ ν = (n : ℝ) ^ (-(ξ / 2 - ν)) * r := by
      rw [hr, ← Real.rpow_add hn0]; congr 1; ring
    rw [e]
    have hq : 0 ≤ (n : ℝ) ^ (-(ξ / 2 - ν)) := by positivity
    have : Cf * (n : ℝ) ^ (-(ξ / 2 - ν)) ≤ η / 4 := by
      calc Cf * (n : ℝ) ^ (-(ξ / 2 - ν)) ≤ (Cf + 1) * (η / (4 * (Cf + 1))) := by
            gcongr; linarith
        _ = η / 4 := by field_simp
    calc Cf * ((n : ℝ) ^ (-(ξ / 2 - ν)) * r) = (Cf * (n : ℝ) ^ (-(ξ / 2 - ν))) * r := by ring
      _ ≤ (η / 4) * r := by gcongr
      _ ≤ η * (fve_L ξ n : ℝ) / 2 := by nlinarith
  · have e : r ^ 2 = (n : ℝ) ^ (-(1 - ξ)) * n := by
      have h1 : (n : ℝ) ^ (-(1 - ξ)) * n = (n : ℝ) ^ (-(1 - ξ) + 1) := by
        rw [Real.rpow_add hn0, Real.rpow_one]
      rw [h1, hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      congr 1; push_cast; ring
    have hq : 0 ≤ (n : ℝ) ^ (-(1 - ξ)) := by positivity
    calc M * (fve_L ξ n : ℝ) ^ 2 ≤ |M| * r ^ 2 := by
          have : (fve_L ξ n : ℝ) ^ 2 ≤ r ^ 2 := by gcongr
          have : M * (fve_L ξ n : ℝ) ^ 2 ≤ |M| * (fve_L ξ n : ℝ) ^ 2 := by
            gcongr; exact le_abs_self M
          nlinarith [abs_nonneg M]
      _ = (|M| * (n : ℝ) ^ (-(1 - ξ))) * n := by rw [e]; ring
      _ ≤ δ * n := by
          gcongr
          calc |M| * (n : ℝ) ^ (-(1 - ξ)) ≤ (|M| + 1) * (δ / (|M| + 1)) := by
                gcongr; linarith
            _ = δ := by field_simp

end FV
