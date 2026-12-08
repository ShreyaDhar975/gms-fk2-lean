import FV.LargeBlockCenteredOrder

/-!
# FV §10, Lemma 39, centered estimate: the deterministic selection step

Paper l.4093-4119. On the event `fvl_c_Core X D N r a b` (a qualifying dual switch pair
`(ι₀, θ₀)`, a later switch pair `(ι₁, θ₁)` with envelope in `[-D, D]`, and outer perimeters
`≥ b √r` for all switch pairs up to `ι₁` whose envelope is not inside `[-N, N]`), together with
the event `fvl_c_Small X N A` of FV Result 21 (all root-surrounding loops with envelope in
`[-N, N]` have outer perimeter `≤ A √N`) and `A √N < a √r + 1`, the innermost qualifying dual
loop exists, its next outer loop has envelope in `[-D, D]` and perimeter `≥ b √r`:
`fvl_A X 0 (-D) D r a b` (`fvl_c_A_of_core`).
-/

open Sheffield Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical

noncomputable section

namespace FV

/-- The core event of the probabilistic argument (l.4093-4119). -/
def fvl_c_Core (X : Seq) (D N : ℤ) (r : ℕ) (a b : ℝ) : Prop :=
  ∃ ι₀ θ₀ ι₁ θ₁, fvl_sw X 0 ι₀ θ₀ ∧ fdir X θ₀ = .H ∧ fvl_qual r a (fvc_outerLen X θ₀).toNat ∧
    fvl_sw X 0 ι₁ θ₁ ∧ ι₀ < ι₁ ∧ -D ≤ mOf X θ₁ ∧ θ₁ ≤ D ∧
    ∀ ι θ, fvl_sw X 0 ι θ → ι ≤ ι₁ → ¬ (-N ≤ mOf X θ ∧ θ ≤ N) →
      b * Real.sqrt r ≤ (fvc_outerLen X θ : ℝ) - 1

/-- The good event of FV Result 21 at scale `N`. -/
def fvl_c_Small (X : Seq) (N : ℕ) (A : ℝ) : Prop :=
  ∀ o, fvc_rootOK X o → -(N : ℤ) ≤ mOf X o → o ≤ N → (fvc_outerLen X o : ℝ) ≤ A * Real.sqrt N

/-- Small loops do not qualify. -/
lemma fvl_c_not_qual {X : Seq} {N : ℕ} {A a : ℝ} {r : ℕ} (ha : 0 < a) (hS : fvl_c_Small X N A)
    (hA : A * Real.sqrt N < a * Real.sqrt r + 1) {ι θ : ℤ} (hw : fvl_sw X 0 ι θ)
    (hin : -(N : ℤ) ≤ mOf X θ ∧ θ ≤ N) : ¬ fvl_qual r a (fvc_outerLen X θ).toNat := by
  rintro ⟨h1, -⟩
  have hL := hS θ (fvl_c_rootOK hw) hin.1 hin.2
  have har : 0 ≤ a * Real.sqrt r := by positivity
  rcases le_or_gt 0 (fvc_outerLen X θ) with h | h
  · have : ((fvc_outerLen X θ).toNat : ℝ) = (fvc_outerLen X θ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h
    linarith
  · have : (fvc_outerLen X θ).toNat = 0 := Int.toNat_of_nonpos h.le
    rw [this] at h1; push_cast at h1; linarith

/-- **Deterministic selection step** (l.4093-4119). -/
theorem fvl_c_A_of_core {X : Seq} {D : ℤ} {N r : ℕ} {A a b : ℝ} (ha : 0 < a)
    (hC : fvl_c_Core X D N r a b) (hS : fvl_c_Small X N A)
    (hA : A * Real.sqrt N < a * Real.sqrt r + 1) : fvl_A X 0 (-D) D r a b := by
  obtain ⟨ι₀, θ₀, ι₁, θ₁, h0, hH0, hq0, h1, h01, hD1, hD2, hb⟩ := hC
  -- the innermost qualifying dual switch
  set S := (Finset.Icc 1 ι₀).filter (fun ι => ∃ θ, fvl_sw X 0 ι θ ∧ fdir X θ = .H ∧
    fvl_qual r a (fvc_outerLen X θ).toNat) with hSdef
  have hι0 : 1 ≤ ι₀ := by have := h0.1.2.2; omega
  have hSne : S.Nonempty := ⟨ι₀, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hι0, le_rfl⟩,
    θ₀, h0, hH0, hq0⟩⟩
  set ι := S.min' hSne
  have hιS := Finset.mem_filter.1 (S.min'_mem hSne)
  obtain ⟨θ, hw, hH, hq⟩ := hιS.2
  have hιι0 : ι ≤ ι₀ := (Finset.mem_Icc.1 hιS.1).2
  have hinner : ∀ ι'' θ'', fvl_sw X 0 ι'' θ'' → ι'' < ι → fdir X θ'' = .H →
      ¬ fvl_qual r a (fvc_outerLen X θ'').toNat := by
    intro ι'' θ'' hw'' hlt hH'' hq''
    have hmem : ι'' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2
      ⟨by have := hw''.1.2.2; omega, by omega⟩, θ'', hw'', hH'', hq''⟩
    have := S.min'_le ι'' hmem; omega
  -- the next switch
  set T := (Finset.Icc (ι + 1) ι₁).filter (fun ι' => ∃ θ', fvl_sw X 0 ι' θ') with hTdef
  have hTne : T.Nonempty := ⟨ι₁, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, le_rfl⟩,
    θ₁, h1⟩⟩
  set ι' := T.min' hTne
  have hι'T := Finset.mem_filter.1 (T.min'_mem hTne)
  obtain ⟨θ', hw'⟩ := hι'T.2
  have hι' := Finset.mem_Icc.1 hι'T.1
  have hnext : ∀ ι'' θ'', fvl_sw X 0 ι'' θ'' → ι < ι'' → ι' ≤ ι'' := by
    intro ι'' θ'' hw'' hlt
    by_cases hle : ι'' ≤ ι₁
    · exact T.min'_le ι'' (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hle⟩, θ'', hw''⟩)
    · omega
  have hn1 := fvl_c_sw_nest hw' h1 hι'.2
  have hbd : b * Real.sqrt r ≤ (fvc_outerLen X θ' : ℝ) - 1 := by
    refine hb ι' θ' hw' hι'.2 fun hin => ?_
    have hn := fvl_c_sw_nest hw hw' (by omega)
    exact fvl_c_not_qual ha hS hA hw ⟨by omega, by omega⟩ hq
  exact ⟨ι, θ, ι', θ', hw, hH, hq, hinner, hw', by omega, hnext, by omega, by omega, hbd⟩

end FV
