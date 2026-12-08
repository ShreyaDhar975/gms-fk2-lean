import FV.CompletionTimeLam

/-!
# FV chunk D2, result 32: successive independent trials ("stop at the first success")

Fresh blocks of deterministic lengths `ℓ 0, ℓ 1, …` are read backwards after an initial
history `x` (`|x| = N`); block `i` occupies `[−(N+o(i+1)), −(N+o(i))−1]`, `o(i) = ∑_{i'<i} ℓ i'`.
`fve_T_trials` decomposes `E ∩ S_x` along the first successful block (a finite disjoint union
of events determined by deterministic-length histories) and applies a per-history bound.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- Offsets `o(i) = ∑_{i' < i} ℓ i'`. -/
def fve_T_off (ℓ : ℕ → ℕ) (i : ℕ) : ℕ := ∑ i' ∈ Finset.range i, ℓ i'

lemma fve_T_off_succ (ℓ : ℕ → ℕ) (i : ℕ) : fve_T_off ℓ (i + 1) = fve_T_off ℓ i + ℓ i := by
  simp [fve_T_off, Finset.sum_range_succ]

lemma fve_T_off_mono (ℓ : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : fve_T_off ℓ i ≤ fve_T_off ℓ j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- The "all previous trials failed" events. -/
def fve_T_D (x : List Sym) (Succ : ℕ → Set Seq) : ℕ → Set Seq
  | 0 => fve_S x
  | i + 1 => fve_T_D x Succ i ∩ (Succ i)ᶜ

lemma fve_T_D_sub (x : List Sym) (Succ : ℕ → Set Seq) : ∀ i, fve_T_D x Succ i ⊆ fve_S x
  | 0 => subset_rfl
  | i + 1 => inter_subset_left.trans (fve_T_D_sub x Succ i)

section trials

variable (p : unitInterval) (x : List Sym) (ℓ : ℕ → ℕ) (Succ : ℕ → Set Seq)
  (hSucc : ∀ i, DepOn (Finset.Icc (-((x.length + fve_T_off ℓ (i + 1) : ℕ) : ℤ))
    (-((x.length + fve_T_off ℓ i : ℕ) : ℤ) - 1)) (Succ i))

include hSucc in
lemma fve_T_D_depOn : ∀ i, DepOn (Finset.Icc (-((x.length + fve_T_off ℓ i : ℕ) : ℤ)) (-1))
    (fve_T_D x Succ i)
  | 0 => by show DepOn _ (fve_S x); simpa [fve_T_off] using fve_T_depOn_S x
  | i + 1 => by
    have h1 := fve_T_off_mono ℓ (Nat.le_add_right i 1)
    refine fve_T_depOn_inter (fve_T_depOn_mono ?_ (fve_T_D_depOn i))
      (fve_T_depOn_compl (fve_T_depOn_mono ?_ (hSucc i)))
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; push_cast at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; push_cast at hk ⊢; omega

lemma fve_T_disj (i : ℕ) : Disjoint (Finset.Icc (-((x.length + fve_T_off ℓ i : ℕ) : ℤ)) (-1))
    (Finset.Icc (-((x.length + fve_T_off ℓ (i + 1) : ℕ) : ℤ))
      (-((x.length + fve_T_off ℓ i : ℕ) : ℤ) - 1)) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  simp only [Finset.mem_Icc] at hk hk'
  omega

include hSucc in
lemma fve_T_D_measure {r : ℝ} (hr : 0 ≤ r) (K : ℕ)
    (hfail : ∀ i < K, (mu p (Succ i)ᶜ).toReal ≤ r) :
    ∀ i ≤ K, (mu p (fve_T_D x Succ i)).toReal ≤ r ^ i * (mu p (fve_S x)).toReal
  | 0, _ => by simp [fve_T_D]
  | i + 1, hi => by
    have ih := fve_T_D_measure hr K hfail i (by omega)
    show (mu p (fve_T_D x Succ i ∩ (Succ i)ᶜ)).toReal ≤ _
    rw [fve_T_indep_real p (fve_T_disj x ℓ i) (fve_T_D_depOn x ℓ Succ hSucc i)
      (fve_T_depOn_compl (hSucc i))]
    have h2 := hfail i (by omega)
    have h0 : 0 ≤ (mu p (fve_T_D x Succ i)).toReal := ENNReal.toReal_nonneg
    calc (mu p (fve_T_D x Succ i)).toReal * (mu p (Succ i)ᶜ).toReal
        ≤ (r ^ i * (mu p (fve_S x)).toReal) * r := mul_le_mul ih h2 ENNReal.toReal_nonneg
          (by positivity)
      _ = r ^ (i + 1) * (mu p (fve_S x)).toReal := by ring

lemma fve_T_cover (K : ℕ) : fve_S x ⊆ fve_T_D x Succ K ∪
    ⋃ i ∈ Finset.range K, (fve_T_D x Succ i ∩ Succ i) := by
  induction K with
  | zero => intro X hX; exact Or.inl hX
  | succ K ih =>
    intro X hX
    rcases ih hX with h | h
    · by_cases hs : X ∈ Succ K
      · refine Or.inr (mem_iUnion₂.2 ⟨K, Finset.self_mem_range_succ K, h, hs⟩)
      · exact Or.inl ⟨h, hs⟩
    · obtain ⟨i, hi, h'⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by
        have := Finset.mem_range.1 hi; omega), h'⟩)

include hSucc in
/-- **Stop at the first successful trial.** -/
theorem fve_T_trials {r : ℝ} (hr : 0 ≤ r) (K : ℕ)
    (hfail : ∀ i < K, (mu p (Succ i)ᶜ).toReal ≤ r) (E G : Set Seq) (β : ℕ → ℝ)
    (hβ : ∀ i, 0 ≤ β i)
    (hz : ∀ i < K, ∀ z : List Sym, z.length = x.length + fve_T_off ℓ (i + 1) →
      fve_S z ⊆ fve_S x ∩ Succ i →
      (mu p (E ∩ G ∩ fve_S z)).toReal ≤ β i * (mu p (fve_S z)).toReal) :
    (mu p (E ∩ fve_S x)).toReal ≤ (mu p (Gᶜ ∩ fve_S x)).toReal +
      r ^ K * (mu p (fve_S x)).toReal +
      ∑ i ∈ Finset.range K, β i * r ^ i * (mu p (fve_S x)).toReal := by
  have hsub : E ∩ fve_S x ⊆ ((Gᶜ ∩ fve_S x) ∪ fve_T_D x Succ K) ∪
      ⋃ i ∈ Finset.range K, ((E ∩ G) ∩ (fve_T_D x Succ i ∩ Succ i)) := by
    rintro X ⟨hE, hX⟩
    by_cases hG : X ∈ G
    · rcases fve_T_cover x Succ K hX with h | h
      · exact Or.inl (Or.inr h)
      · obtain ⟨i, hi, h'⟩ := mem_iUnion₂.1 h
        exact Or.inr (mem_iUnion₂.2 ⟨i, hi, ⟨hE, hG⟩, h'⟩)
    · exact Or.inl (Or.inl ⟨hG, hX⟩)
  have hterm : ∀ i ∈ Finset.range K, (mu p ((E ∩ G) ∩ (fve_T_D x Succ i ∩ Succ i))).toReal ≤
      β i * r ^ i * (mu p (fve_S x)).toReal := by
    intro i hi
    have hiK := Finset.mem_range.1 hi
    have hdep : DepOn (Finset.Icc (-((x.length + fve_T_off ℓ (i + 1) : ℕ) : ℤ)) (-1))
        (fve_T_D x Succ i ∩ Succ i) := by
      have h1 := fve_T_off_mono ℓ (Nat.le_add_right i 1)
      refine fve_T_depOn_inter (fve_T_depOn_mono ?_ (fve_T_D_depOn x ℓ Succ hSucc i))
        (fve_T_depOn_mono ?_ (hSucc i))
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; push_cast at hk ⊢; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; push_cast at hk ⊢; omega
    have h1 := fve_T_hist_bound p hdep (E ∩ G) (hβ i) (fun z hz1 hz2 =>
      hz i hiK z hz1 (fun X hX => ⟨fve_T_D_sub x Succ i (hz2 hX).1, (hz2 hX).2⟩))
    have h2 : (mu p (fve_T_D x Succ i ∩ Succ i)).toReal ≤ (mu p (fve_T_D x Succ i)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_left)
    have h3 := fve_T_D_measure p x ℓ Succ hSucc hr K hfail i hiK.le
    calc _ ≤ β i * (mu p (fve_T_D x Succ i ∩ Succ i)).toReal := h1
      _ ≤ β i * (r ^ i * (mu p (fve_S x)).toReal) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (hβ i)
      _ = _ := by ring
  have hDK := fve_T_D_measure p x ℓ Succ hSucc hr K hfail K le_rfl
  simp only [← measureReal_def] at hterm hDK ⊢
  calc (mu p).real (E ∩ fve_S x)
      ≤ (mu p).real (((Gᶜ ∩ fve_S x) ∪ fve_T_D x Succ K) ∪
          ⋃ i ∈ Finset.range K, ((E ∩ G) ∩ (fve_T_D x Succ i ∩ Succ i))) := measureReal_mono hsub
    _ ≤ (mu p).real ((Gᶜ ∩ fve_S x) ∪ fve_T_D x Succ K) +
        (mu p).real (⋃ i ∈ Finset.range K, ((E ∩ G) ∩ (fve_T_D x Succ i ∩ Succ i))) :=
        measureReal_union_le _ _
    _ ≤ ((mu p).real (Gᶜ ∩ fve_S x) + (mu p).real (fve_T_D x Succ K)) +
        ∑ i ∈ Finset.range K, (mu p).real ((E ∩ G) ∩ (fve_T_D x Succ i ∩ Succ i)) :=
        add_le_add (measureReal_union_le _ _) (measureReal_biUnion_finset_le _ _)
    _ ≤ ((mu p).real (Gᶜ ∩ fve_S x) + r ^ K * (mu p).real (fve_S x)) +
        ∑ i ∈ Finset.range K, β i * r ^ i * (mu p).real (fve_S x) :=
        add_le_add (add_le_add le_rfl hDK) (Finset.sum_le_sum hterm)

end trials

end FV
