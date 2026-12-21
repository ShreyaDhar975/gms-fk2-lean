import FV.OpenComp0
import FV.OpenCompA4

/-!
# `fvz_detConv`: the deterministic mark convergence

Proof of `fvz_DetConvStmt` (FV/OpenComp0.lean). With `α = -b₀/θ`, `q = -x/θ`, `β = -a₀/θ`:

* `fvz_a_contMax` (FV/OpenCompA1.lean): the maximal cone interval `[v_Z(T), T]` of the real
  window `(α, β)` containing `q`, which is also the maximal cone interval of a rational outer
  window `(α', β')`;
* `fvz_a_contMark` (FV/OpenCompA2.lean): the continuum mark is `(-θT, -θ v_Z(T), dir)`;
* `fvz_a_disc` (FV/OpenCompA4.lean): the discrete maximal intervals `(mₙ, iₙ)` of `n(α', β')`
  containing `qn` satisfy `iₙ/n → T`, `mₙ/n → v_Z(T)`, with eventually the right burger type;
* `fvz_a_blockMark` (FV/OpenCompA3.lean): for `n = ⌊θ N_j⌋₊`, eventually the block mark of
  `τ_1 Xs_n` in the window `ws_j` is the block interval `(-iₙ/N_j, (1-mₙ)/N_j, dir)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS

/-- **Deterministic mark convergence** (`fvz_DetConvStmt`). -/
theorem fvz_detConv : fvz_DetConvStmt := by
  intro Xs Zh θ δ win hθ hδ hδ1 hwin hb hqex hZh hX hit hreg hcmr hrp N ws hN hws
  obtain ⟨q, hq⟩ := hqex
  obtain ⟨a0, b0, x⟩ := win
  have hwin' := hwin
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hwin
  simp only at hw1 hw2 hw3 hw4 hb hq hrp ⊢
  set Z := extUp Zh with hZdef
  -- the reference window
  have hαq : -b0 / θ < q := by rw [hq]; exact div_lt_div_of_pos_right (by linarith) hθ
  have hqβ : (q : ℝ) < -a0 / θ := by rw [hq]; exact div_lt_div_of_pos_right (by linarith) hθ
  have hβ : -a0 / θ < 0 := div_neg_of_neg_of_pos (by linarith) hθ
  obtain ⟨α', β', T, hα', hβ', hβ'0, hTmax, h1, h2, h3, h4, hdom⟩ :=
    fvz_a_contMax (continuous_extUp hZh) hreg hcmr hαq hqβ hβ hrp
  set V := vZ Z T
  rw [fvz_a_contMark hZh hθ hwin' hb hreg hTmax.1 h1 (by rw [← hq]; exact h2)
    (by rw [← hq]; exact h3) h4 (fun σ hσ e1 e2 e3 e4 => hdom σ hσ e1 (hq ▸ e2) (hq ▸ e3) e4)]
  -- the discrete maximal intervals
  have hαq' : α' < q := by exact_mod_cast hα'.trans hαq
  have hqβ' : q < β' := by exact_mod_cast hqβ.trans hβ'
  have hβ0 : β' < 0 := by exact_mod_cast hβ'0
  obtain ⟨pr, hev, hI, hM⟩ := fvz_a_disc hZh hX hit hreg hαq' hqβ' hβ0 hTmax h2 h3
  -- the block lengths and the reference indices
  set nj : ℕ → ℕ := fun j => ⌊θ * N j⌋₊
  have hNr : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hnj : Tendsto nj atTop atTop :=
    tendsto_nat_floor_atTop.comp (hNr.const_mul_atTop hθ)
  have hρ : Tendsto (fun j => (nj j : ℝ) / N j) atTop (𝓝 θ) :=
    (tendsto_nat_floor_mul_div_atTop hθ.le).comp hNr
  have hA : Tendsto (fun j => ((pr (nj j)).2 : ℝ) / (nj j)) atTop (𝓝 T) := hI.comp hnj
  have hB : Tendsto (fun j => ((pr (nj j)).1 : ℝ) / (nj j)) atTop (𝓝 V) := hM.comp hnj
  have hinvN : Tendsto (fun j => 1 / (N j : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hNr
  have hW1 : Tendsto (fun j => (ws j).1) atTop (𝓝 a0) := (continuous_fst.tendsto _).comp hws
  have hW2 : Tendsto (fun j => (ws j).2.1) atTop (𝓝 b0) :=
    (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hws)
  have hW3 : Tendsto (fun j => (ws j).2.2) atTop (𝓝 x) :=
    (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hws)
  have hNpos : ∀ᶠ j in atTop, 0 < N j := hN.eventually (eventually_gt_atTop 0)
  have hmulN : ∀ {u v : ℕ → ℝ} {L1 L2 : ℝ}, Tendsto u atTop (𝓝 L1) → Tendsto v atTop (𝓝 L2) →
      L1 < L2 → ∀ᶠ j in atTop, u j * N j < v j * N j := by
    intro u v L1 L2 hu hv hL
    filter_upwards [hu.eventually_lt hv hL, hNpos] with j hj hj0
    exact mul_lt_mul_of_pos_right hj (by exact_mod_cast hj0)
  set A := fun j => ((pr (nj j)).2 : ℝ) / (nj j)
  set B := fun j => ((pr (nj j)).1 : ℝ) / (nj j)
  set ρ := fun j => (nj j : ℝ) / N j
  -- the six compatibility conditions
  have k1 := hmulN (hρ.const_mul (α' : ℝ)) (hinvN.sub hW2)
    (show (α' : ℝ) * θ < 0 - b0 by have := hα'; rw [lt_div_iff₀ hθ] at this; linarith)
  have k2 := hmulN hW1.neg (hρ.const_mul (β' : ℝ))
    (show -a0 < (β' : ℝ) * θ by have := hβ'; rw [div_lt_iff₀ hθ] at this; linarith)
  have k3 := hmulN (hB.mul hρ) hW3.neg
    (show V * θ < -x by have := h2; rw [hq, lt_div_iff₀ hθ] at this; linarith)
  have k4 := hmulN (hinvN.sub hW3) (hA.mul hρ)
    (show 0 - x < T * θ by have := h3; rw [hq, div_lt_iff₀ hθ] at this; linarith)
  have k5 := hmulN (hinvN.sub hW2) (hB.mul hρ)
    (show 0 - b0 < V * θ by have := h1; rw [div_lt_iff₀ hθ] at this; linarith)
  have k6 := hmulN (hA.mul hρ) hW1.neg
    (show T * θ < -a0 by have := h4; rw [lt_div_iff₀ hθ] at this; linarith)
  set d0 : ℝ := if (Z V).1 = (Z T).1 then 1 else 2
  have key : Tendsto (fun j => (-(A j * ρ j), 1 / (N j : ℝ) - B j * ρ j, d0)) atTop
      (𝓝 (-θ * T, -θ * V, d0)) := by
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
    · convert (hA.mul hρ).neg using 2; ring
    · convert hinvN.sub (hB.mul hρ) using 2; ring
  refine key.congr' ?_
  filter_upwards [hnj.eventually hev, hNpos, k1, k2, k3, k4, k5, k6,
    hW1.eventually (lt_mem_nhds hw1), hW2.eventually (gt_mem_nhds hw4)]
    with j hj hN0 e1 e2 e3 e4 e5 e6 hpos hle1
  obtain ⟨hn1, hmax, ham, hai, hdir⟩ := hj
  have hN0' : (0 : ℝ) < N j := by exact_mod_cast hN0
  have hn0' : (0 : ℝ) < nj j := by exact_mod_cast hn1
  have hρN : ρ j * N j = nj j := by simp only [ρ]; field_simp
  have hAN : A j * ρ j * N j = (pr (nj j)).2 := by simp only [A, ρ]; field_simp
  have hBN : B j * ρ j * N j = (pr (nj j)).1 := by simp only [B, ρ]; field_simp
  have h1N : 1 / (N j : ℝ) * N j = 1 := by field_simp
  have hbm := fvz_a_blockMark (N := N j) (n := nj j) (W := Xs (nj j)) (w1 := (ws j).1)
    (w2 := (ws j).2.1) (w3 := (ws j).2.2) hN0 hmax ⟨ham, hai⟩ hpos hle1.le
    (by have := e1; rw [mul_assoc, hρN, sub_mul, h1N] at this; linarith)
    (by have := e2; rw [mul_assoc, hρN] at this; linarith)
    (by have := e3; rw [hBN] at this; linarith)
    (by have := e4; rw [hAN, sub_mul, h1N] at this; linarith)
    (by have := e5; rw [hBN, sub_mul, h1N] at this; linarith)
    (by have := e6; rw [hAN] at this; linarith)
  show _ = fvp_g_blockMark (N j) (GMS.FS.tr 1 (Xs (nj j))) ((ws j).1, (ws j).2.1, (ws j).2.2)
  rw [hbm]
  have hd : (if Xs (nj j) (pr (nj j)).1 = .burger .H then (1 : ℝ) else 2) = d0 := by
    by_cases h : (Z V).1 = (Z T).1
    · rw [if_pos (hdir.2 h)]; simp only [d0, if_pos h]
    · rw [if_neg (mt hdir.1 h)]; simp only [d0, if_neg h]
  rw [hd]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [A, ρ]; field_simp
  · simp only [B, ρ]; field_simp

end FV
