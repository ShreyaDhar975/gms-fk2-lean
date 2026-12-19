import FV.Open39Couple

/-!
# FV Lemma 39, centred estimate: choice of the constants and union bounds (l.4087-4119)

`fvs_coreL_prob`: on any probability space carrying words `Xs n` of law `mu p` such that a.s.
`Good`, `fvo_PathProps` and `fvs_RootTypes` hold, for all `d, u > 0`, every bound `amax > 0` and
every positive rule `e = ef a`, there are `a ∈ (0, amax]`, `b > 0` with
`mu p {¬ fvs_CoreL X ⌈dr⌉ ⌈ef(a) r⌉ r a b} ≤ u` for large `r`.

The random constants of the paper (liminf constants, the loop indices `j₀, j₁, k₋`) are handled
by continuity from below of the (outer) measure along monotone families of pathwise events
(`fvs_U`, `fvs_Q`); a.s.-eventual ⟹ probability via the measurable local events `fvs_Sat`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.LP GMS.PS GMS.XA Sheffield

lemma fvs_Q_mono {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq} {d a e b b' : ℝ} (h : b' ≤ b)
    (H : fvs_Q Z Xs d a e b) : fvs_Q Z Xs d a e b' := by
  obtain ⟨σ, E, bs, hS, j₀, j₁, k, h01, hH, h1, h2, hk1, hk2, hj₀, hL⟩ := H
  exact ⟨σ, E, bs, hS, j₀, j₁, k, h01, hH, h1, h2, hk1, hk2, hj₀,
    fun j hj1 hj2 => fvs_LenGt_mono h (hL j hj1 hj2)⟩

/-- The measurable local version of the core event. -/
def fvs_Sat (D N : ℤ) (r : ℕ) (a b : ℝ) : Set Seq :=
  {X | ∃ X', AllM X' ∧ (∀ i ∈ Finset.Icc (-D) D, X' i = X i) ∧ fvs_CoreL X' D N r a b}

lemma fvs_Sat_meas (D N : ℤ) (r : ℕ) (a b : ℝ) : MeasurableSet (fvs_Sat D N r a b) := by
  have hdep : Sheffield.Proved.IS.DepOn (Finset.Icc (-D) D) (fvs_Sat D N r a b) := by
    intro X Y h
    exact ⟨fun ⟨X', h1, h2, h3⟩ => ⟨X', h1, fun i hi => (h2 i hi).trans (h i hi), h3⟩,
      fun ⟨X', h1, h2, h3⟩ => ⟨X', h1, fun i hi => (h2 i hi).trans (h i hi).symm, h3⟩⟩
  exact hdep.measurableSet

lemma fvs_of_Sat {X : Seq} (hA : AllM X) {D N : ℤ} {r : ℕ} {a b : ℝ}
    (h : X ∈ fvs_Sat D N r a b) : fvs_CoreL X D N r a b := by
  obtain ⟨X', h1, h2, h3⟩ := h
  exact fvs_CoreL_of h1 hA (fun j hj1 hj2 => h2 j (Finset.mem_Icc.2 ⟨hj1, hj2⟩)) h3

lemma fvs_mono_inv : Antitone fun m : ℕ => 1 / ((m : ℝ) + 1) := by
  intro m m' h
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right h 1

lemma fvs_one_sub_le (u : ℝ) : 1 - ENNReal.ofReal (1 - u) ≤ ENNReal.ofReal u := by
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (u + (1 - u)) := by ring_nf; simp
    _ ≤ ENNReal.ofReal u + ENNReal.ofReal (1 - u) := ENNReal.ofReal_add_le

lemma fvs_lt_one {u : ℝ} (hu : 0 < u) : ENNReal.ofReal (1 - u) < 1 := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

/-- The probabilistic choice of the constants. -/
theorem fvs_coreL_prob (p : unitInterval) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ → ℝ × ℝ} {Xs : ℕ → Ω → Seq}
    (hXm : ∀ n, Measurable (Xs n)) (hlaw : ∀ n, P.map (Xs n) = mu p)
    (h0 : ∀ᵐ ω ∂P, Good (Z ω) (fun n => Xs n ω) ∧ fvo_PathProps (Z ω) ∧ fvs_RootTypes (Z ω))
    {d u amax : ℝ} (hd : 0 < d) (hu : 0 < u) (hamax : 0 < amax) (ef : ℝ → ℝ)
    (hef : ∀ a, 0 < a → 0 < ef a) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ amax ∧ 0 < b ∧ ∀ᶠ r : ℕ in atTop,
      mu p {X | ¬ fvs_CoreL X (⌈d * r⌉₊ : ℤ) (⌈ef a * r⌉₊ : ℤ) r a b} ≤ ENNReal.ofReal u := by
  classical
  set Ω₀ := {ω | Good (Z ω) (fun n => Xs n ω) ∧ fvo_PathProps (Z ω) ∧ fvs_RootTypes (Z ω)}
  have hΩ₀ : P Ω₀ᶜ = 0 := by
    rw [ae_iff] at h0; exact h0
  -- step 1: the selected hamburger loop
  set U : ℕ → Set Ω := fun m => {ω | fvs_U (Z ω) (fun n => Xs n ω) d (1 / ((m : ℝ) + 1))}
  have hUm : Monotone U := fun m m' h ω hω => fvs_U_mono (fvs_mono_inv h) hω
  have hU1 : P (⋃ m, U m) = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ ≤ P ((⋃ m, U m) ∪ Ω₀ᶜ) := measure_mono fun ω _ => by
          by_cases h : ω ∈ Ω₀
          · obtain ⟨m, hm⟩ := fvs_U_of h.1 h.2.1 h.2.2 hd
            exact Or.inl (mem_iUnion.2 ⟨m, hm⟩)
          · exact Or.inr h
      _ ≤ P (⋃ m, U m) + P Ω₀ᶜ := measure_union_le _ _
      _ = P (⋃ m, U m) := by rw [hΩ₀, add_zero]
  have hu4 : 0 < u / 4 := by positivity
  obtain ⟨m₁, hm₁⟩ := ((tendsto_measure_iUnion_atTop hUm).eventually
    (lt_mem_nhds (hU1 ▸ fvs_lt_one hu4))).exists
  set a := min (1 / ((m₁ : ℝ) + 1)) amax
  have ha : 0 < a := lt_min (by positivity) hamax
  set e := ef a
  have he := hef a ha
  -- step 2: the inner loop and the perimeter threshold
  set V : ℕ → Set Ω := fun m => {ω | fvs_Q (Z ω) (fun n => Xs n ω) d a e (1 / ((m : ℝ) + 1))}
  have hVm : Monotone V := fun m m' h ω hω => fvs_Q_mono (fvs_mono_inv h) hω
  have hV : ENNReal.ofReal (1 - u / 4) < P (⋃ m, V m) := by
    refine lt_of_lt_of_le hm₁ ?_
    calc P (U m₁) ≤ P ((⋃ m, V m) ∪ Ω₀ᶜ) := measure_mono fun ω hω => by
          by_cases h : ω ∈ Ω₀
          · obtain ⟨m, hm⟩ := fvs_Q_of he (fvs_U_mono (min_le_left _ _) hω)
            exact Or.inl (mem_iUnion.2 ⟨m, hm⟩)
          · exact Or.inr h
      _ ≤ P (⋃ m, V m) + P Ω₀ᶜ := measure_union_le _ _
      _ = P (⋃ m, V m) := by rw [hΩ₀, add_zero]
  have hlt2 : ENNReal.ofReal (1 - u / 2) ≤ ENNReal.ofReal (1 - u / 4) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨m₂, hm₂⟩ := ((tendsto_measure_iUnion_atTop hVm).eventually
    (lt_mem_nhds (lt_of_le_of_lt hlt2 hV))).exists
  set b := 1 / ((m₂ : ℝ) + 1)
  have hb : 0 < b := by positivity
  refine ⟨a, b, ha, min_le_right _ _, hb, ?_⟩
  -- step 3: a.s.-eventual ⟹ probability
  set D : ℕ → ℤ := fun r => (⌈d * r⌉₊ : ℤ)
  set N : ℕ → ℤ := fun r => (⌈e * r⌉₊ : ℤ)
  set G : ℕ → Set Ω := fun r => Xs r ⁻¹' fvs_Sat (D r) (N r) r a b
  have hGm : ∀ r, MeasurableSet (G r) := fun r => hXm r (fvs_Sat_meas _ _ _ _ _)
  set W : ℕ → Set Ω := fun n => ⋂ r ∈ Ici n, G r
  have hWm : Monotone W := fun n n' h ω hω => by
    simp only [W, mem_iInter] at hω ⊢
    exact fun r hr => hω r (le_trans h hr)
  have hW : ENNReal.ofReal (1 - u / 2) < P (⋃ n, W n) := by
    refine lt_of_lt_of_le hm₂ ?_
    calc P (V m₂) ≤ P ((⋃ n, W n) ∪ Ω₀ᶜ) := measure_mono fun ω hω => by
          by_cases h : ω ∈ Ω₀
          · obtain ⟨n, hn⟩ := eventually_atTop.1 (fvs_core_eventually hd ha he hb hω)
            refine Or.inl (mem_iUnion.2 ⟨n, ?_⟩)
            simp only [W, mem_iInter]
            exact fun r hr => ⟨Xs r ω, h.1.allm r, fun _ _ => rfl, hn r hr⟩
          · exact Or.inr h
      _ ≤ P (⋃ n, W n) + P Ω₀ᶜ := measure_union_le _ _
      _ = P (⋃ n, W n) := by rw [hΩ₀, add_zero]
  have hlt3 : ENNReal.ofReal (1 - u) ≤ ENNReal.ofReal (1 - u / 2) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_measure_iUnion_atTop hWm).eventually
    (lt_mem_nhds (lt_of_le_of_lt hlt3 hW)))
  filter_upwards [eventually_ge_atTop n₀] with r hr
  have hPG : ENNReal.ofReal (1 - u) ≤ P (G r) :=
    (hn₀ r hr).le.trans (measure_mono fun ω hω => by
      simp only [W, mem_iInter] at hω; exact hω r (mem_Ici.2 le_rfl))
  have hnull : mu p {X | AllM X}ᶜ = 0 := GMS.LP.ae_allM p
  calc mu p {X | ¬ fvs_CoreL X (D r) (N r) r a b}
      ≤ mu p ((fvs_Sat (D r) (N r) r a b)ᶜ ∪ {X | AllM X}ᶜ) := measure_mono fun X hX => by
        by_cases hA : AllM X
        · exact Or.inl fun hS => hX (fvs_of_Sat hA hS)
        · exact Or.inr hA
    _ ≤ mu p (fvs_Sat (D r) (N r) r a b)ᶜ + mu p {X | AllM X}ᶜ := measure_union_le _ _
    _ = P (G r)ᶜ := by
        rw [hnull, add_zero, ← hlaw r, Measure.map_apply (hXm r) (fvs_Sat_meas _ _ _ _ _).compl]
        rfl
    _ = 1 - P (G r) := prob_compl_eq_one_sub (hGm r)
    _ ≤ 1 - ENNReal.ofReal (1 - u) := tsub_le_tsub_left hPG _
    _ ≤ ENNReal.ofReal u := fvs_one_sub_le u

end FV
