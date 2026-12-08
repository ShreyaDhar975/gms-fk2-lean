import FV.CompletionDiamWord

/-!
# FV result 36, probabilistic tools

* `fve_D_hist_fresh`: a history `x` and an event of the fresh word `θ^{−|x|}X` are independent
  (product structure of `mu p`), in the form `μ(S_x ∩ θ⁻¹F) ≤ μ(S_x) μ(F)`;
* `fve_D_strip_bound`: the strip estimate (the translate form of eq. `lc-small-strip`,
  tex l.3209-3214), jointly with a history: the probability that some increment `X(−j,−i−1)`
  with `a ≤ i < j ≤ b` has reduced length `> T` is at most
  `(b−a+1)² C₁ exp(−C₂ T / (2√(b−a)))` times `μ(S_x)`;
* `fve_D_exp_poly`: `exp(−c n^β) ≤ M n^{−P}`;
* `fve_D_regsum`: completion bound for events determined by the observed regularized history
  (summation of the last assertion of Lemma `lc-compact-buffer` over observed words).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- Events of the fresh word, pulled back by `ep5R_sh m`, depend on coordinates `< −m`. -/
lemma fve_D_depOn_sh {N : ℕ} {F : Set Seq} (hF : DepOn (Finset.Icc (-(N : ℤ)) (-1)) F) (m : ℕ) :
    DepOn (Finset.Icc (-((m + N : ℕ) : ℤ)) (-(m : ℤ) - 1)) (ep5R_sh m ⁻¹' F) := by
  intro X X' h
  simp only [Set.mem_preimage]
  apply hF
  intro i hi
  simp only [Finset.mem_Icc] at hi
  simp only [ep5R_sh]
  apply h
  simp only [Finset.mem_Icc]; push_cast; omega

/-- Independence of a history and a later event. -/
lemma fve_D_hist_indep (p : unitInterval) (x : List Sym) {a b : ℤ} (hb : b < -(x.length : ℤ))
    {A : Set Seq} (hA : DepOn (Finset.Icc a b) A) :
    mu p (fve_S x ∩ A) = mu p (fve_S x) * mu p A := by
  apply Sheffield.Proved.IS.indep_inter p (S := Finset.Icc (-(x.length : ℤ)) (-1))
    (T := Finset.Icc a b)
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_Icc] at hi hi'
    omega
  · exact fvd_R_segDep x
  · exact hA

/-- A history and an event of the fresh word `θ^{−|x|}X`. -/
lemma fve_D_hist_fresh (p : unitInterval) (x : List Sym) {N : ℕ} {F : Set Seq}
    (hF : DepOn (Finset.Icc (-(N : ℤ)) (-1)) F) :
    mu p (fve_S x ∩ ep5R_sh x.length ⁻¹' F) ≤ mu p (fve_S x) * mu p F := by
  rw [fve_D_hist_indep p x (a := -((x.length + N : ℕ) : ℤ)) (b := -(x.length : ℤ) - 1)
    (by omega) (fve_D_depOn_sh hF x.length)]
  exact mul_le_mul_right (ep5R_sh_le p _ _) _

/-- The strip event: all increments `X(−j,−i−1)`, `a ≤ i < j ≤ b`, have reduced length `≤ T`. -/
def fve_D_strip (a b : ℕ) (T : ℝ) : Set Seq :=
  {X | ∀ i j : ℕ, a ≤ i → i < j → j ≤ b → ((window X (-(j : ℤ)) (-(i : ℤ) - 1)).length : ℝ) ≤ T}

lemma fve_D_depOn_blk (i j : ℕ) (T : ℝ) :
    DepOn (Finset.Icc (-(j : ℤ)) (-(i : ℤ) - 1))
      {X : Seq | T < ((window X (-(j : ℤ)) (-(i : ℤ) - 1)).length : ℝ)} := by
  intro X X' h
  simp only [Set.mem_ofPred_eq]
  rw [window_congr_Icc h]

/-- **The small-strip estimate** (eq. `lc-small-strip`, translate form, jointly with a history
`x` with `|x| ≤ a`). -/
theorem fve_D_strip_bound (p : unitInterval) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (x : List Sym) (a b : ℕ), x.length ≤ a → a < b →
      ∀ T : ℝ, 0 < T →
        (mu p (fve_S x ∩ (fve_D_strip a b T)ᶜ)).toReal ≤
          ((b - a + 1 : ℕ) : ℝ) ^ 2 * (C₁ * Real.exp (-(C₂ * (T / (2 * √((b - a : ℕ) : ℝ)))))) *
            (mu p (fve_S x)).toReal := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := ep5R_blk_tail p
  refine ⟨C₁, C₂, hC₁, hC₂, fun x a b hxa hab T hT => ?_⟩
  set e : ℝ := C₁ * Real.exp (-(C₂ * (T / (2 * √((b - a : ℕ) : ℝ))))) with he
  have he0 : 0 ≤ e := by positivity
  set I := (Finset.Icc a b ×ˢ Finset.Icc a b).filter (fun ij : ℕ × ℕ => ij.1 < ij.2)
  set B : ℕ × ℕ → Set Seq := fun ij =>
    {X : Seq | T < ((window X (-(ij.2 : ℤ)) (-(ij.1 : ℤ) - 1)).length : ℝ)}
  have hsub : fve_S x ∩ (fve_D_strip a b T)ᶜ ⊆ ⋃ ij ∈ I, fve_S x ∩ B ij := by
    intro X ⟨hX, hX'⟩
    simp only [fve_D_strip, Set.mem_compl_iff, Set.mem_ofPred_eq] at hX'
    push Not at hX'
    obtain ⟨i, j, hi, hij, hj, hlt⟩ := hX'
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨(i, j), ?_, hX, hlt⟩
    simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have hterm : ∀ ij ∈ I, mu p (fve_S x ∩ B ij) ≤ mu p (fve_S x) * ENNReal.ofReal e := by
    intro ij hij
    simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hij
    rw [fve_D_hist_indep p x (a := -(ij.2 : ℤ)) (b := -(ij.1 : ℤ) - 1) (by omega)
      (fve_D_depOn_blk ij.1 ij.2 T)]
    refine mul_le_mul_right ((hb ij.1 ij.2 hij.2 T hT).trans (ENNReal.ofReal_le_ofReal ?_)) _
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hC₁.le
    apply Real.exp_le_exp.2
    have hl : (1 : ℝ) ≤ ((ij.2 - ij.1 : ℕ) : ℝ) := by
      have : 1 ≤ ij.2 - ij.1 := by omega
      exact_mod_cast this
    have hle : ((ij.2 - ij.1 : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) := by
      have : ij.2 - ij.1 ≤ b - a := by omega
      exact_mod_cast this
    have hs1 : 0 < √((ij.2 - ij.1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hs2 : √((ij.2 - ij.1 : ℕ) : ℝ) ≤ √((b - a : ℕ) : ℝ) := Real.sqrt_le_sqrt hle
    have : T / (2 * √((b - a : ℕ) : ℝ)) ≤ T / (2 * √((ij.2 - ij.1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left hT.le (by positivity) (by linarith)
    nlinarith
  have hcard : (I.card : ℝ) ≤ ((b - a + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : I.card ≤ (Finset.Icc a b ×ˢ Finset.Icc a b).card := Finset.card_filter_le _ _
    rw [Finset.card_product, Nat.card_Icc] at h1
    have : I.card ≤ (b - a + 1) ^ 2 := by
      rw [sq]; convert h1 using 2 <;> omega
    exact_mod_cast this
  have hfin : mu p (fve_S x ∩ (fve_D_strip a b T)ᶜ) ≤
      (I.card : ℝ≥0∞) * (mu p (fve_S x) * ENNReal.ofReal e) := by
    calc _ ≤ mu p (⋃ ij ∈ I, fve_S x ∩ B ij) := measure_mono hsub
      _ ≤ ∑ ij ∈ I, mu p (fve_S x ∩ B ij) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ij ∈ I, mu p (fve_S x) * ENNReal.ofReal e := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfin' := ENNReal.toReal_mono (by finiteness) hfin
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal he0] at hfin'
  simp only [ENNReal.toReal_natCast] at hfin'
  calc _ ≤ (I.card : ℝ) * ((mu p (fve_S x)).toReal * e) := hfin'
    _ ≤ ((b - a + 1 : ℕ) : ℝ) ^ 2 * ((mu p (fve_S x)).toReal * e) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- `exp(−c n^β) ≤ M n^{−P}` for `n ≥ 1`. -/
lemma fve_D_exp_poly {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (P : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, 1 ≤ y → Real.exp (-(c * y ^ β)) ≤ M * y ^ (-P) := by
  set k : ℕ := ⌈max P 0 / β⌉₊
  have hk : max P 0 ≤ β * k := by
    have := Nat.le_ceil (max P 0 / β)
    rw [div_le_iff₀ hβ] at this; linarith
  refine ⟨(k.factorial : ℝ) / c ^ k, by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hyb : 0 < y ^ β := Real.rpow_pos_of_pos hy0 _
  have hz : 0 < c * y ^ β := mul_pos hc hyb
  have h1 := Real.pow_div_factorial_le_exp _ hz.le k
  have h2 : Real.exp (-(c * y ^ β)) ≤ (k.factorial : ℝ) / (c * y ^ β) ^ k := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    rw [div_le_iff₀ (by positivity)] at h1
    have hpos : 0 < (c * y ^ β) ^ k := by positivity
    calc (1 : ℝ) = (c * y ^ β) ^ k / (c * y ^ β) ^ k := (div_self hpos.ne').symm
      _ ≤ Real.exp (c * y ^ β) * k.factorial / (c * y ^ β) ^ k :=
          div_le_div_of_nonneg_right h1 hpos.le
      _ = _ := by ring
  have e1 : (k.factorial : ℝ) / (c * y ^ β) ^ k =
      (k.factorial : ℝ) / c ^ k * (y ^ β) ^ (-(k : ℝ)) := by
    rw [mul_pow, Real.rpow_neg hyb.le, Real.rpow_natCast]; field_simp
  have e2 : (y ^ β) ^ (-(k : ℝ)) ≤ y ^ (-P) := by
    rw [← Real.rpow_mul hy0.le]
    apply Real.rpow_le_rpow_of_exponent_le hy
    have := le_max_left P 0
    nlinarith
  calc _ ≤ _ := h2
    _ = _ := e1
    _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)

/-! ## Summation over observed regularized words -/

/-- **Completion bound for events determined by the observed regularized history.** If `D ⊆ S` is
determined by the observed word `X_{−τ}⋯X_{−1}` (within `S`) and, for every observed word `w` of a
point of `D`, `μ(E ∩ E_w) ≤ c μ(E_w)`, then `μ(E ∩ D) ≤ c μ(D)`. -/
lemma fve_D_regsum (p : unitInterval) {S : Set Seq} {τ : Seq → ℕ} (hReg : fvd_R_Regular S τ)
    (E D : Set Seq) (hDS : D ⊆ S)
    (hdet : ∀ X ∈ D, ∀ X' ∈ S, segment X' (-(τ X' : ℤ)) (-1) = segment X (-(τ X : ℤ)) (-1) →
      X' ∈ D)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ X ∈ D, (mu p (E ∩ fvd_R_Ew S τ (segment X (-(τ X : ℤ)) (-1)))).toReal ≤
      c * (mu p (fvd_R_Ew S τ (segment X (-(τ X : ℤ)) (-1)))).toReal) :
    (mu p (E ∩ D)).toReal ≤ c * (mu p D).toReal := by
  set W : Set (List Sym) := {w | ∃ X ∈ D, segment X (-(τ X : ℤ)) (-1) = w}
  set F : List Sym → Set Seq := fun w => if w ∈ W then fvd_R_Ew S τ w else ∅
  have hFD : ∀ w, F w ⊆ D := by
    intro w X hX
    simp only [F] at hX
    split_ifs at hX with hw
    · obtain ⟨X₀, hX₀, rfl⟩ := hw
      exact hdet X₀ hX₀ X hX.1 hX.2
    · exact absurd hX (Set.notMem_empty _)
  have hDU : D = ⋃ w, F w := by
    apply Set.Subset.antisymm
    · intro X hX
      simp only [Set.mem_iUnion]
      refine ⟨segment X (-(τ X : ℤ)) (-1), ?_⟩
      simp only [F]
      rw [if_pos (show _ ∈ W from ⟨X, hX, rfl⟩)]
      exact ⟨hDS hX, rfl⟩
    · exact Set.iUnion_subset hFD
  have hmeas : ∀ w, MeasurableSet (F w) := by
    intro w; simp only [F]; split_ifs
    · exact fvd_R_Ew_measurable hReg w
    · exact MeasurableSet.empty
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro w w' hww'
    rw [Function.onFun, Set.disjoint_left]
    intro X hX hX'
    have h1 : X ∈ fvd_R_Ew S τ w := by
      simp only [F] at hX; split_ifs at hX; exact hX; exact absurd hX (Set.notMem_empty _)
    have h2 : X ∈ fvd_R_Ew S τ w' := by
      simp only [F] at hX'; split_ifs at hX'; exact hX'; exact absurd hX' (Set.notMem_empty _)
    exact hww' (h1.2.symm.trans h2.2)
  have hterm : ∀ w, mu p (E ∩ F w) ≤ ENNReal.ofReal c * mu p (F w) := by
    intro w
    simp only [F]
    split_ifs with hw
    · obtain ⟨X₀, hX₀, rfl⟩ := hw
      have := hb X₀ hX₀
      rw [← ENNReal.ofReal_toReal (a := mu p (E ∩ _)) (by finiteness),
        ← ENNReal.ofReal_toReal (a := mu p (fvd_R_Ew S τ _)) (by finiteness),
        ← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal this
    · simp
  have hmain : mu p (E ∩ D) ≤ ENNReal.ofReal c * mu p D := by
    calc mu p (E ∩ D) = mu p (⋃ w, E ∩ F w) := by rw [hDU, Set.inter_iUnion]
      _ ≤ ∑' w, mu p (E ∩ F w) := measure_iUnion_le _
      _ ≤ ∑' w, ENNReal.ofReal c * mu p (F w) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal c * mu p (⋃ w, F w) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion hdisj hmeas]
      _ = ENNReal.ofReal c * mu p D := by rw [← hDU]
  have := ENNReal.toReal_mono (by finiteness) hmain
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at this

end FV
