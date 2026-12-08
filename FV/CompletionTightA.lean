import FV.CompletionTightA1

/-!
# FV result 37, part (a): the typed counts are tight under `E_n^l`

Proposition `lc-conditioned-tightness` (tex l.3758-3804), part (a). Proof: on `E_n^l`, outside
four rare events — leaving the endpoint box (result 34a), many flexible orders (`fve_FewF`), a
long final segment `X(−j,−m−1)` (result 36), and a discrete oscillation of `X_{−m}⋯X_{−1}`
(transferred from `P[·| J > m]` by result 34b and bounded by the meander theorem together with
the tightness of the meander law, `fve_B_UU_small`) — every pair `i, j ≤ n` with `|i−j| ≤ ηn`
has `|Δh| + |Δc| ≤ ε√n`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

set_option maxHeartbeats 1000000 in
/-- **Proposition `lc-conditioned-tightness`, part (a)** (result 37). -/
theorem fve_lc_tightness_a {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀)
    (hPot0 : fve_Potter ψ₀) (hPot2 : fve_Potter (psi2 p)) (hF : fve_FewF p ν)
    (h31 : fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁) (h34a : fve_Stmt34a p ν ξ ε₀ ε₁)
    (h34b : fve_Stmt34b p ν ξ ε₀ ε₁) (h36 : fve_Stmt36 p ν ξ ε₀ ε₁)
    (hMED : Imported.MeanderEndpointDensity) :
    ∀ q : ℝ, 0 < q → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ l : ℕ, fve_lOK ξ ε₀ n l →
      (mu p (fve_E ξ ε₁ n l ∩ {X | ∃ i j : ℕ, i ≤ n ∧ j ≤ n ∧ ((i : ℝ) - j) ≤ η * n ∧
          ((j : ℝ) - i) ≤ η * n ∧
          ε * √(n : ℝ) < |(cO (window X (-(i : ℤ)) (-1)) .H : ℝ) - cO (window X (-(j : ℤ)) (-1)) .H| +
            |(cO (window X (-(i : ℤ)) (-1)) .C : ℝ) - cO (window X (-(j : ℤ)) (-1)) .C|})).toReal ≤
        q * (mu p (fve_E ξ ε₁ n l)).toReal := by
  have hpar' := hpar
  obtain ⟨hp0, hp, -, hν2, -, -, -, -⟩ := hpar'
  intro q hq ε hε
  set q' := q / 4 with hq'def
  have hq' : 0 < q' := by positivity
  obtain ⟨C0, hC0, h34a'⟩ := h34a q' hq'
  set C := max C0 4
  have hC4 : 4 ≤ C := le_max_right _ _
  have hC1 : 1 < C := by linarith
  obtain ⟨K, hK, h34b'⟩ := h34b C hC1
  obtain ⟨A, hA, h36'⟩ := h36 C hC1 q' hq'
  set δ := min (1 / 4) ((ε / (8 * A)) ^ 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδA : 2 * A * √δ ≤ ε / 4 := by
    have : √δ ≤ ε / (8 * A) := by
      rw [← Real.sqrt_sq (show 0 ≤ ε / (8 * A) by positivity)]
      exact Real.sqrt_le_sqrt (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * A by positivity)
    calc 2 * A * √δ ≤ 2 * A * (ε / (8 * A)) := this
      _ = ε / 4 := by field_simp; ring
  obtain ⟨r, hr, hBl⟩ := fve_B_Box_lower hP hpar hF hMED hC4 hδ0 hδ1
  obtain ⟨Cc⟩ := hP.SC p hp0 hp
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨Mhat, hM⟩ := GMS.PS.exists_meanderLaw hP.Shi hP.Shi2 hP.Sup hP.NotMin hP.MU hP.MC hP.ML
    (P' := Cc.P) Cc.B Cc.hB Cc.hind p hp0 hp
  obtain ⟨η, hη, hUU⟩ := fve_B_UU_small hM hν2 hδ0 hδ1 hε (τ := q' * r / K) (by positivity)
  refine ⟨η, hη, ?_⟩
  obtain ⟨n1, h1⟩ := h34a' δ hδ0 hδ1
  obtain ⟨n2, h2⟩ := h34b' δ hδ0 hδ1
  obtain ⟨n3, h3⟩ := h36' δ hδ0 hδ1
  obtain ⟨n4, h4⟩ := fve_B_fewF_E hP hpar hψ hPot0 hPot2 hF h31 hMED q' hq'
  obtain ⟨n5, h5⟩ := eventually_atTop.1 (hBl.and hUU)
  refine ⟨max (max n1 n2) (max (max n3 n4) (max n5 1)), fun n hn l hl => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn1, hn2⟩, ⟨hn3, hn4⟩, hn5, hn0'⟩ := hn
  by_cases hodd : ¬ Odd (n + l)
  · rw [fve_B_E_empty hodd]; simp
  push Not at hodd
  set m := fve_m δ n
  set E := fve_E ξ ε₁ n l
  set W := fve_B_W ν C δ n
  set B := fve_Box ν C δ n
  set G := fve_B_Fin A δ n
  set FB := {X : Seq | ∃ j : ℕ, j ≤ n ∧ (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))}
  set U := fve_B_UU ((n : ℝ) ^ ν) (ε * √(n : ℝ) / 2) (η * n) m
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn0'
  obtain ⟨-, hm1', -⟩ := fve_B_m_facts hδ0 (by linarith) n
  have hmn : m < n := by
    have : (m : ℝ) < n := by nlinarith
    exact_mod_cast this
  have hEJ : ∀ X ∈ E, m < Jtime X := fun X hX => by rw [hX.1]; exact hmn
  have hBW : B ⊆ W := fun X hX => hX.2
  have hWE : E ∩ W ⊆ B := fun X ⟨hE, hW⟩ => ⟨hEJ X hE, hW⟩
  have hsq : 2 * A * √(δ * n) ≤ ε * √(n : ℝ) / 4 := by
    rw [Real.sqrt_mul hδ0.le]
    have := mul_le_mul_of_nonneg_right hδA (Real.sqrt_nonneg (n : ℝ))
    linarith
  have hεn : 0 ≤ ε * √(n : ℝ) := by positivity
  have hηn : 0 ≤ η * n := by positivity
  -- the cover
  have hcover : E ∩ {X | ∃ i j : ℕ, i ≤ n ∧ j ≤ n ∧ ((i : ℝ) - j) ≤ η * n ∧
          ((j : ℝ) - i) ≤ η * n ∧
          ε * √(n : ℝ) < |(cO (window X (-(i : ℤ)) (-1)) .H : ℝ) - cO (window X (-(j : ℤ)) (-1)) .H| +
            |(cO (window X (-(i : ℤ)) (-1)) .C : ℝ) - cO (window X (-(j : ℤ)) (-1)) .C|} ⊆
      ((E \ W ∪ E ∩ FB) ∪ E ∩ Gᶜ ∩ W) ∪ U ∩ B ∩ E := by
    rintro X ⟨hXE, i, j, hi, hj, hij1, hij2, hosc⟩
    change ε * √(n : ℝ) < fve_B_dHC X i j at hosc
    by_cases hXW : X ∈ W
    swap
    · exact Or.inl (Or.inl (Or.inl ⟨hXE, hXW⟩))
    by_cases hXF : X ∈ FB
    · exact Or.inl (Or.inl (Or.inr ⟨hXE, hXF⟩))
    by_cases hXG : X ∈ G
    swap
    · exact Or.inl (Or.inr ⟨⟨hXE, hXG⟩, hXW⟩)
    refine Or.inr ⟨⟨⟨fun k hk => le_of_not_gt fun h => hXF ⟨k, hk.trans hmn.le, h⟩, ?_⟩,
      hWE ⟨hXE, hXW⟩⟩, hXE⟩
    have hfin : ∀ k, m ≤ k → k ≤ n → fve_B_dHC X k m ≤ ε * √(n : ℝ) / 4 := fun k hk hkn =>
      (fve_B_dHC_fin X hk).trans (by have := hXG k hk hkn; linarith)
    have t := fve_B_dHC_tri X i j m
    rcases le_or_gt i m with him | hmi <;> rcases le_or_gt j m with hjm | hmj
    · exact ⟨i, j, him, hjm, hij1, hij2, by linarith⟩
    · have := hfin j hmj.le hj
      rw [fve_B_dHC_comm X m j] at t
      refine ⟨i, m, him, le_rfl, ?_, ?_, by linarith⟩
      · have : (i : ℝ) ≤ m := by exact_mod_cast him
        linarith
      · have : (m : ℝ) ≤ j := by exact_mod_cast hmj.le
        linarith
    · have := hfin i hmi.le hi
      refine ⟨m, j, le_rfl, hjm, ?_, ?_, by linarith⟩
      · have : (m : ℝ) ≤ i := by exact_mod_cast hmi.le
        linarith
      · have : (j : ℝ) ≤ m := by exact_mod_cast hjm
        linarith
    · have := hfin i hmi.le hi
      have := hfin j hmj.le hj
      rw [fve_B_dHC_comm X m j] at t
      exfalso; linarith
  -- the four bounds
  set μE := (mu p E).toReal
  have hμE : 0 ≤ μE := ENNReal.toReal_nonneg
  have b1 : (mu p (E \ W)).toReal ≤ q' * μE := by
    have e := measure_inter_add_sdiff (μ := mu p) E (fve_B_measurable_W ν C δ n)
    have e' : (mu p (E ∩ W)).toReal + (mu p (E \ W)).toReal = μE := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), e]
    have h1' := h1 n hn1 l hl
    have : (mu p (E ∩ fve_Box ν C0 δ n)).toReal ≤ (mu p (E ∩ W)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.inter_subset_inter_right _
        ((fve_B_Box_mono hC0.le (le_max_left _ _)).trans hBW)))
    linarith
  have b2 : (mu p (E ∩ FB)).toReal ≤ q' * μE := h4 n hn4 l hl
  have b3 : (mu p (E ∩ Gᶜ ∩ W)).toReal ≤ q' * μE := by
    have hs := fve_B_sum_ratio (mu p) m E G W (fve_B_measurable_W ν C δ n) (ENNReal.ofReal q')
      (fun x => ?_)
    · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hs
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq'.le] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hq'.le)
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
    by_cases hx : x.length = m ∧ fve_histBox ν C δ n x
    · have hWG : W ∩ fve_B_G m x = fve_S x := by
        rw [← fve_B_G_eq_S hx.1]
        ext X
        simp only [Set.mem_inter_iff, fve_B_G, Set.mem_ofPred_eq, W, fve_B_W]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by rw [h]; exact hx.2, h⟩
      rw [hWG]
      have h36x := h3 n hn3 l hl hodd x hx.1 hx.2
      have e := measure_inter_add_sdiff (μ := mu p) (E ∩ fve_S x) (fve_B_measurable_Fin A δ n)
      have e' : (mu p (E ∩ fve_S x ∩ G)).toReal + (mu p ((E ∩ fve_S x) \ G)).toReal =
          (mu p (E ∩ fve_S x)).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), e]
      have hset : E ∩ Gᶜ ∩ fve_S x = (E ∩ fve_S x) \ G := by
        ext X; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
      rw [hset]
      refine (ENNReal.toReal_le_toReal (measure_ne_top _ _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).1 ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq'.le]
      change (1 - q') * (mu p (E ∩ fve_S x)).toReal ≤ (mu p (E ∩ fve_S x ∩ G)).toReal at h36x
      linarith
    · have hWG : W ∩ fve_B_G m x = ∅ := by
        ext X
        simp only [Set.mem_inter_iff, fve_B_G, Set.mem_ofPred_eq, W, fve_B_W,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hX hXx
        rw [hXx] at hX
        exact hx ⟨by rw [← hXx]; exact fve_B_seg_length m X, hX⟩
      simp [hWG]
  have b4 : (mu p (U ∩ B ∩ E)).toReal ≤ q' * μE := by
    obtain ⟨k1, -⟩ := h2 n hn2 l hl hodd U (fve_B_depOn_UU _ _ _ m)
    obtain ⟨h5a, h5b⟩ := h5 n hn5
    set μB := (mu p B).toReal
    set μJ := (mu p (fve_B_Jn m)).toReal
    have hUB : (mu p (U ∩ B)).toReal ≤ (mu p (fve_B_Jn m ∩ U)).toReal := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      rintro X ⟨hXU, hXB⟩
      exact ⟨fvd_R_J_lt hXB.1, hXU⟩
    have hEB : (mu p (E ∩ B)).toReal ≤ μE :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
    have hμJ : 0 ≤ μJ := ENNReal.toReal_nonneg
    by_cases hB0 : μB = 0
    · have : (mu p (U ∩ B ∩ E)).toReal ≤ μB :=
        ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (Set.inter_subset_left.trans Set.inter_subset_right))
      rw [hB0] at this
      exact this.trans (by positivity)
    have hBpos : 0 < μB := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hB0)
    have hK0 : 0 < K := by linarith
    have c1 : K * (mu p (U ∩ B)).toReal * (mu p (E ∩ B)).toReal ≤ K * (q' * r / K * μJ) * μE := by
      have := hUB.trans h5b
      exact mul_le_mul (mul_le_mul_of_nonneg_left this hK0.le) hEB ENNReal.toReal_nonneg
        (by positivity)
    have c2 : K * (q' * r / K * μJ) * μE = q' * μE * (r * μJ) := by field_simp
    have c3 : q' * μE * (r * μJ) ≤ q' * μE * μB := mul_le_mul_of_nonneg_left h5a (by positivity)
    have : (mu p (U ∩ B ∩ E)).toReal * μB ≤ q' * μE * μB := by linarith
    exact le_of_mul_le_mul_right this hBpos
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcover)).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  have u2 := measureReal_union_le (μ := mu p) (E \ W ∪ E ∩ FB) (E ∩ Gᶜ ∩ W)
  have u3 := measureReal_union_le (μ := mu p) (E \ W) (E ∩ FB)
  simp only [measureReal_def] at u2 u3 ⊢
  have : q' * μE = q / 4 * μE := by rw [hq'def]
  linarith

end FV
