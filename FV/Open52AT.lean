import FV.Open52Defs
import FV.Open52AT2

/-!
# `fvq_StmtKDShift`: translation continuity of the killed `Σ`-bridge kernel on the quadrant

`fvqa_KDShift`: for `0 < p < 1/2`, premise `Imported.WedgeKernelCK` only. The whitening map is
linear, so the translated quadrant kernel is the translated wedge kernel
(`fvqa_KD_shift_eq`), and the wedge statement is `fvqa_shift_unif` (FV/Open52AT2.lean), proved
by writing `fvx_Kc` as a Lebesgue integral against a Cartesian density (polar change of
variables, FV/Open52AT1.lean), translation invariance of Lebesgue measure, pointwise continuity
of the series kernel, one-sided Scheffé and compactness.
-/

open Real MeasureTheory Set Filter Topology
noncomputable section
namespace FV

lemma fvqa_white_add (p : ℝ) (x w : ℝ × ℝ) :
    fvx_white p (x + w) = fvx_white p x + fvx_white p w := by
  ext <;> simp only [fvx_white, Prod.fst_add, Prod.snd_add] <;> ring

lemma fvqa_white_sub (p : ℝ) (x w : ℝ × ℝ) :
    fvx_white p (x - w) = fvx_white p x - fvx_white p w := by
  ext <;> simp only [fvx_white, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- The translated quadrant kernel is the translated wedge kernel. -/
lemma fvqa_KD_shift_eq (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {j : ℕ} (τ : Fin (j + 1) → ℝ) (a c : ℝ) (F : (Fin (j + 1) → ℝ × ℝ) → ℝ)
    (w x y : ℝ × ℝ) :
    fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c (fun u => F fun i => w + u i)
        (x - w) (y - w) =
      fvx_Kc (fvx_omega p) τ a c
        (fun u => (fun z => F fun i => (fvx_whiteH p hp0 hp1).symm (z i))
          fun i => fvx_whiteH p hp0 hp1 w + u i)
        (fvx_whiteH p hp0 hp1 x - fvx_whiteH p hp0 hp1 w)
        (fvx_whiteH p hp0 hp1 y - fvx_whiteH p hp0 hp1 w) := by
  set e := fvx_whiteH p hp0 hp1
  have hsub : ∀ u v : ℝ × ℝ, e (u - v) = e u - e v := fvqa_white_sub p
  have hadd : ∀ u v : ℝ × ℝ, e (u + v) = e u + e v := fvqa_white_add p
  have hs : ∀ z : ℝ × ℝ, w + e.symm z = e.symm (e w + z) := fun z => by
    rw [eq_comm, e.symm_apply_eq, hadd, e.apply_symm_apply]
  unfold fvx_KD
  rw [hsub, hsub]
  simp only [hs]

/-- **`fvq_StmtKDShift`** (translation continuity of the killed `Σ`-bridge kernel, uniform on
compact subsets of `D × D`). -/
theorem fvqa_KDShift (hCK : Imported.WedgeKernelCK) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) : fvq_StmtKDShift p hp0 hp1 := by
  intro j τ a c hτ ha hc F hF ⟨C, hC⟩ K hK hKD ε hε
  obtain ⟨hω1, hω2⟩ := fvx_omega_range p hp0 hp1
  set e := fvx_whiteH p hp0 hp1 with he
  set G : (Fin (j + 1) → ℝ × ℝ) → ℝ := fun z => F fun i => e.symm (z i) with hGdef
  have hG : Measurable G := hF.comp (Measurable.of_eval fun i =>
    e.symm.continuous.measurable.comp (measurable_pi_apply i))
  have hGC : ∀ z, |G z| ≤ C := fun z => hC _
  set ee : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun xy => (e xy.1, e xy.2) with hee
  have heec : Continuous ee :=
    (e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)
  have hKW : ee '' K ⊆ fvx_Wc (fvx_omega p) ×ˢ fvx_Wc (fvx_omega p) := by
    rintro _ ⟨xy, hxy, rfl⟩
    exact ⟨(fvx_whiteH_quadrant p hp0 hp1 _).1 (hKD hxy).1,
      (fvx_whiteH_quadrant p hp0 hp1 _).1 (hKD hxy).2⟩
  have hU := fvqa_shift_unif hCK (fvx_omega p) hω1 hω2 τ hτ a c ha hc hG hGC
    (hK.image heec) hKW hε
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.1 hU
  obtain ⟨η, hη, hηe⟩ := Metric.continuousAt_iff.1 e.continuous.continuousAt δ hδ
  refine ⟨η, hη, fun w hw xy hxy => ?_⟩
  have hew : dist (e w) 0 < δ := by
    have := hηe (x := w) (by rwa [dist_zero_right])
    rwa [he, fvx_whiteH_zero] at this
  have key := hδU hew (ee xy) ⟨xy, hxy, rfl⟩
  rw [fvqa_KD_shift_eq p hp0 hp1 τ a c F w xy.1 xy.2]
  exact key

end FV
