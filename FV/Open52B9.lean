import FV.Open52B8

/-!
# FV §14–15 (`fvqb_CAT`), part 9: floors, the per-`n` environment, the hitting time `T`

* `fvqb_floor_le`, `fvqb_floor_near`, `fvqb_k_bounds`: elementary bounds for `⌊rN⌋`, `k`;
* `fvqb_DH.env`: eventually, `N^{-1/2}(H_j, C_j)` is `δ`-close to `f r` for all `j ≤ N` before `J`
  after the prefix and all `r` with `|j/N - r| ≤ η`;
* `fvqb_T_props`: the first hitting time `T = inf{r ≥ t : U(r) ≤ √α}` of a continuous path.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

lemma fvqb_floor_le {r : ℝ} (hr : 0 ≤ r) {N : ℕ} (hN : 0 < N) :
    (⌊r * N⌋₊ : ℝ) / N ≤ r := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN0]; exact Nat.floor_le (by positivity)

lemma fvqb_floor_gt {r : ℝ} {N : ℕ} (hN : 0 < N) : r - 1 / N < (⌊r * N⌋₊ : ℝ) / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [lt_div_iff₀ hN0, sub_mul, one_div, inv_mul_cancel₀ hN0.ne']
  linarith [Nat.lt_floor_add_one (r * N)]

lemma fvqb_floor_near {r : ℝ} (hr : 0 ≤ r) {N : ℕ} (hN : 0 < N) :
    |(⌊r * N⌋₊ : ℝ) / N - r| ≤ 1 / N := by
  rw [abs_le]; constructor <;> linarith [fvqb_floor_le hr hN, fvqb_floor_gt (r := r) hN]

lemma fvqb_floor_le_N {r : ℝ} (hr : r ≤ 1) (N : ℕ) : ⌊r * N⌋₊ ≤ N := by
  apply Nat.floor_le_of_le
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

lemma fvqb_floor_lt_N {r : ℝ} (hr : r < 1) {N : ℕ} (hN : 0 < N) : ⌊r * N⌋₊ < N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rcases lt_or_ge (r * N) 0 with h | h
  · rw [Nat.floor_eq_zero.2 (by linarith)]; exact hN
  · exact (Nat.floor_lt h).2 (by nlinarith)

lemma fvqb_k_bounds {α : ℝ} (hα : 0 < α) (N : ℕ) :
    (fvf_k N α : ℝ) ≤ Real.sqrt α * Real.sqrt N ∧
      Real.sqrt α * Real.sqrt N - 1 < fvf_k N α := by
  unfold fvf_k
  rw [Real.sqrt_mul hα.le]
  have h := Nat.lt_floor_add_one (Real.sqrt α * Real.sqrt N)
  exact ⟨Nat.floor_le (by positivity), by linarith⟩

lemma fvqb_div_sqrt {N : ℕ} (hN : 0 < N) (a : ℝ) :
    (Real.sqrt N)⁻¹ * a = a / Real.sqrt N := by rw [inv_mul_eq_div]

/-- The per-`n` environment. -/
lemma fvqb_DH.env {t ν : ℝ} {f : PathL} {N : ℕ → ℕ} {X : ℕ → Seq} (h : fvqb_DH t ν f N X)
    (hν : ν < 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ᶠ n in atTop, 1 ≤ N n ∧ 1 / (N n : ℝ) ≤ η ∧ 1 / Real.sqrt (N n) ≤ δ ∧
      ∀ j, fvq_j0 (N n) t ≤ j → j ≤ N n → (j : ℕ∞) < fvf_J (X n) →
        ∀ r ∈ Icc (-1 : ℝ) 2, |(j : ℝ) / N n - r| ≤ η →
          |(fvf_H (X n) j : ℝ) / Real.sqrt (N n) - (f r).1| ≤ δ ∧
          |(fvf_C (X n) j : ℝ) / Real.sqrt (N n) - (f r).2| ≤ δ := by
  obtain ⟨η, hη, hU⟩ := h.hTU hν δ hδ
  refine ⟨η, hη, ?_⟩
  have h1 : Tendsto (fun n => 1 / (N n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp h.hN
  have h2 : Tendsto (fun n => 1 / Real.sqrt (N n)) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp h.hN))
    exact this.congr fun n => by simp [Function.comp]
  filter_upwards [hU, h.hN.eventually (eventually_ge_atTop 1),
    h1.eventually (ge_mem_nhds hη), h2.eventually (ge_mem_nhds hδ)] with n hn hN1 h1n h2n
  refine ⟨hN1, h1n, h2n, fun j hj0 hjN hjJ r hr hjr => ?_⟩
  have := hn j hj0 hjN hjJ r hr hjr
  have a1 := fvqb_fst_le this
  have a2 := fvqb_snd_le this
  rw [fvqb_T_fst, fvqb_div_sqrt hN1] at a1
  rw [fvqb_T_snd, fvqb_div_sqrt hN1] at a2
  exact ⟨a1, a2⟩

/-! ## The hitting time `T` -/

lemma fvqb_T_props {α t : ℝ} {f : PathL} (hex : ∃ r, t ≤ r ∧ r < 1 ∧ (f r).1 ≤ Real.sqrt α)
    (ht : Real.sqrt α < (f t).1) :
    t < fvq_T α t f ∧ fvq_T α t f < 1 ∧ (f (fvq_T α t f)).1 = Real.sqrt α ∧
      ∀ s, t ≤ s → s < fvq_T α t f → Real.sqrt α < (f s).1 := by
  obtain ⟨r₁, hr1t, hr11, hr1U⟩ := hex
  set S := {r | t ≤ r ∧ (f r).1 ≤ Real.sqrt α} with hSdef
  have hSc : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le (continuous_fst.comp f.continuous) continuous_const)
  have hne : S.Nonempty := ⟨r₁, hr1t, hr1U⟩
  have hbdd : BddBelow S := ⟨t, fun r hr => hr.1⟩
  have hmem : fvq_T α t f ∈ S := hSc.csInf_mem hne hbdd
  have hle : fvq_T α t f ≤ r₁ := csInf_le hbdd ⟨hr1t, hr1U⟩
  have hbelow : ∀ s, t ≤ s → s < fvq_T α t f → Real.sqrt α < (f s).1 := by
    intro s hs1 hs2
    by_contra hc
    push_neg at hc
    exact absurd (csInf_le hbdd ⟨hs1, hc⟩) (not_le.2 hs2)
  have htT : t < fvq_T α t f := by
    rcases eq_or_lt_of_le hmem.1 with he | hl
    · rw [← he] at hmem; linarith [hmem.2]
    · exact hl
  refine ⟨htT, hle.trans_lt hr11, le_antisymm hmem.2 ?_, hbelow⟩
  -- `U(T) ≥ √α` by continuity from the left
  have hcl : IsClosed {s | Real.sqrt α ≤ (f s).1} :=
    isClosed_le continuous_const (continuous_fst.comp f.continuous)
  have hsub : Ico t (fvq_T α t f) ⊆ {s | Real.sqrt α ≤ (f s).1} :=
    fun s hs => (hbelow s hs.1 hs.2).le
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Ico htT.ne] at this
  exact this ⟨htT.le, le_rfl⟩

/-- A continuous function positive on a compact interval has a positive lower bound there. -/
lemma fvqb_pos_margin {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (hpos : ∀ r ∈ Icc a b, 0 < g r) : ∃ c > 0, ∀ r ∈ Icc a b, c ≤ g r := by
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hg.continuousOn
  exact ⟨g r₀, hpos r₀ hr₀, fun r hr => hmin hr⟩

end FV
