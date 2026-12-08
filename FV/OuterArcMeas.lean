import FV.OuterArcDefs

/-!
# FV §6.4: measurability, nonnegativity and Galmarino's condition for `fvo_T` and `fvo_hit`

The path functionals `fvo_T r N` and `fvo_hit b r L N` (for `0 ≤ r ≤ N`) satisfy the hypotheses
of `Imported.StrongMarkovStop`. The infima are attained minima of compact nonempty sets, and
measurability follows from lower semicontinuity.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace FV

open GMS GMS.FK2

/-! ### A lower semicontinuity criterion for infima -/

/-- If the graph `{(x,u) | u ∈ S x}` is closed, `S x` is bounded below by `α` and nonempty for
every `x`, then `x ↦ sInf (S x)` is lower semicontinuous. -/
theorem fvo_lsc_sInf {X : Type*} [TopologicalSpace X] (S : X → Set ℝ) (α : ℝ)
    (hK : IsClosed {p : X × ℝ | p.2 ∈ S p.1}) (hlb : ∀ x, ∀ u ∈ S x, α ≤ u)
    (hne : ∀ x, (S x).Nonempty) : LowerSemicontinuous (fun x => sInf (S x)) := by
  intro x y hy
  obtain ⟨y', hyy', hy'⟩ := exists_between hy
  have hbdd : ∀ x, BddBelow (S x) := fun x => ⟨α, hlb x⟩
  have hout : ∀ u ∈ Icc α y', ∀ᶠ z : X × ℝ in 𝓝 (x, u), z.2 ∉ S z.1 := by
    intro u hu
    have hx : (x, u) ∈ {p : X × ℝ | p.2 ∈ S p.1}ᶜ := by
      intro hmem
      have := csInf_le (hbdd x) hmem
      linarith [hu.2]
    exact hK.isOpen_compl.mem_nhds hx
  have hev := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun x' u => u ∉ S x') hout
  filter_upwards [hev] with x' hx'
  have : y' ≤ sInf (S x') := by
    apply le_csInf (hne x')
    intro v hv
    by_contra hlt
    push Not at hlt
    exact hx' v ⟨hlb x' v hv, hlt.le⟩ hv
  linarith

/-! ### `fvo_Sset` and `fvo_A` -/

theorem fvo_Sset_eq (r : ℝ) (w : ℝ → ℝ × ℝ) : fvo_Sset r w =
    {a | a ∈ Icc 0 r ∧ ∀ u ∈ Icc 0 r,
      (w a).1 ≤ (w (max a u)).1 ∧ (w a).2 ≤ (w (max a u)).2} := by
  ext a
  simp only [fvo_Sset, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun u hu => h _ ⟨le_max_left _ _, max_le ha.2 hu.2⟩⟩
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun u hu => ?_⟩
    have := h u ⟨ha.1.trans hu.1, hu.2⟩
    rwa [max_eq_right hu.1] at this

theorem fvo_r_mem_Sset {r : ℝ} (hr : 0 ≤ r) (w : ℝ → ℝ × ℝ) : r ∈ fvo_Sset r w := by
  refine ⟨⟨hr, le_rfl⟩, fun u hu => ?_⟩
  have : u = r := le_antisymm hu.2 hu.1
  subst this
  exact ⟨le_rfl, le_rfl⟩

theorem fvo_Sset_subset (r : ℝ) (w : ℝ → ℝ × ℝ) : fvo_Sset r w ⊆ Icc 0 r := fun _ ha => ha.1

theorem fvo_Sset_isClosed (r : ℝ) {w : ℝ → ℝ × ℝ} (hw : Continuous w) :
    IsClosed (fvo_Sset r w) := by
  rw [fvo_Sset_eq, ofPred_and, ofPred_mem_eq]
  refine isClosed_Icc.inter ?_
  simp only [ofPred_forall]
  refine isClosed_iInter fun u => isClosed_iInter fun _ => ?_
  have h2 : Continuous fun a : ℝ => w (max a u) := hw.comp (continuous_id.max continuous_const)
  exact (isClosed_le (continuous_fst.comp hw) (continuous_fst.comp h2)).inter
    (isClosed_le (continuous_snd.comp hw) (continuous_snd.comp h2))

theorem fvo_A_mem {r : ℝ} (hr : 0 ≤ r) {w : ℝ → ℝ × ℝ} (hw : Continuous w) :
    fvo_A r w ∈ fvo_Sset r w :=
  (fvo_Sset_isClosed r hw).csInf_mem ⟨r, fvo_r_mem_Sset hr w⟩ ⟨0, fun _ ha => ha.1.1⟩

theorem fvo_A_mem_Icc {r : ℝ} (hr : 0 ≤ r) {w : ℝ → ℝ × ℝ} (hw : Continuous w) :
    fvo_A r w ∈ Icc 0 r :=
  (fvo_A_mem hr hw).1

theorem fvo_Sset_congr {r : ℝ} {w w' : ℝ → ℝ × ℝ} (h : ∀ s ∈ Icc 0 r, w s = w' s) :
    fvo_Sset r w = fvo_Sset r w' := by
  ext a
  simp only [fvo_Sset, mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hu⟩
    refine ⟨ha, fun u hu' => ?_⟩
    rw [← h a ha, ← h u ⟨ha.1.trans hu'.1, hu'.2⟩]
    exact hu u hu'
  · rintro ⟨ha, hu⟩
    refine ⟨ha, fun u hu' => ?_⟩
    rw [h a ha, h u ⟨ha.1.trans hu'.1, hu'.2⟩]
    exact hu u hu'

theorem fvo_A_congr {r : ℝ} {w w' : ℝ → ℝ × ℝ} (h : ∀ s ∈ Icc 0 r, w s = w' s) :
    fvo_A r w = fvo_A r w' := by
  unfold fvo_A
  rw [fvo_Sset_congr h]

theorem fvo_Sset_graph_closed (r : ℝ) :
    IsClosed {p : PathL × ℝ | p.2 ∈ fvo_Sset r p.1} := by
  have hset : {p : PathL × ℝ | p.2 ∈ fvo_Sset r p.1} = (Prod.snd ⁻¹' Icc 0 r) ∩
      ⋂ u ∈ Icc (0 : ℝ) r, {p : PathL × ℝ | (p.1 p.2).1 ≤ (p.1 (max p.2 u)).1 ∧
        (p.1 p.2).2 ≤ (p.1 (max p.2 u)).2} := by
    ext p
    rw [mem_ofPred_eq, fvo_Sset_eq]
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [hset]
  refine (isClosed_Icc.preimage continuous_snd).inter (isClosed_biInter fun u _ => ?_)
  have h1 : Continuous fun p : PathL × ℝ => p.1 p.2 := continuous_eval
  have h2 : Continuous fun p : PathL × ℝ => p.1 (max p.2 u) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.max continuous_const))
  exact (isClosed_le (continuous_fst.comp h1) (continuous_fst.comp h2)).inter
    (isClosed_le (continuous_snd.comp h1) (continuous_snd.comp h2))

theorem fvo_A_lsc {r : ℝ} (hr : 0 ≤ r) : LowerSemicontinuous (fun w : PathL => fvo_A r w) :=
  fvo_lsc_sInf (fun w : PathL => fvo_Sset r w) 0 (fvo_Sset_graph_closed r)
    (fun _ _ hu => hu.1.1) (fun w => ⟨r, fvo_r_mem_Sset hr w⟩)

theorem fvo_A_measurable (r : ℝ) : Measurable (fun w : PathL => fvo_A r w) := by
  rcases lt_or_ge r 0 with hr | hr
  · have h0 : ∀ w : PathL, fvo_A r w = 0 := fun w => by
      have : fvo_Sset r w = ∅ :=
        subset_empty_iff.1 fun a ha => by linarith [ha.1.1, ha.1.2]
      simp [fvo_A, this]
    simp_rw [h0]
    exact measurable_const
  · exact (fvo_A_lsc hr).measurable

/-! ### `fvo_T` -/

/-- The set whose infimum is `fvo_T r N w`. -/
def fvo_TS (r N : ℝ) (w : ℝ → ℝ × ℝ) : Set ℝ :=
  {u | u ∈ Icc r N ∧ ((w u).1 ≤ (w (fvo_A r w)).1 ∨ (w u).2 ≤ (w (fvo_A r w)).2 ∨ u = N)}

theorem fvo_T_eq (r N : ℝ) (w : ℝ → ℝ × ℝ) : fvo_T r N w = sInf (fvo_TS r N w) := rfl

theorem fvo_TS_isClosed (r N : ℝ) {w : ℝ → ℝ × ℝ} (hw : Continuous w) :
    IsClosed (fvo_TS r N w) :=
  isClosed_Icc.inter ((isClosed_le (continuous_fst.comp hw) continuous_const).union
    ((isClosed_le (continuous_snd.comp hw) continuous_const).union
      (isClosed_eq continuous_id continuous_const)))

theorem fvo_N_mem_TS {r N : ℝ} (hrN : r ≤ N) (w : ℝ → ℝ × ℝ) : N ∈ fvo_TS r N w :=
  ⟨⟨hrN, le_rfl⟩, Or.inr (Or.inr rfl)⟩

theorem fvo_TS_nonempty {r N : ℝ} (hrN : r ≤ N) (w : ℝ → ℝ × ℝ) : (fvo_TS r N w).Nonempty :=
  ⟨N, fvo_N_mem_TS hrN w⟩

theorem fvo_TS_subset (r N : ℝ) (w : ℝ → ℝ × ℝ) : fvo_TS r N w ⊆ Icc r N := fun _ hu => hu.1

theorem fvo_T_mem {r N : ℝ} (hrN : r ≤ N) {w : ℝ → ℝ × ℝ} (hw : Continuous w) :
    fvo_T r N w ∈ fvo_TS r N w :=
  (fvo_TS_isClosed r N hw).csInf_mem (fvo_TS_nonempty hrN w) ⟨r, fun _ hu => hu.1.1⟩

theorem fvo_T_mem_Icc {r N : ℝ} (hrN : r ≤ N) {w : ℝ → ℝ × ℝ} (hw : Continuous w) :
    fvo_T r N w ∈ Icc r N :=
  (fvo_T_mem hrN hw).1

theorem fvo_T_le_of_mem {r N : ℝ} {w : ℝ → ℝ × ℝ} {u : ℝ} (hu : u ∈ fvo_TS r N w) :
    fvo_T r N w ≤ u :=
  csInf_le ⟨r, fun _ hv => hv.1.1⟩ hu

/-- `fvo_T` as a functional of the path and the reference point `c = w(A_r)`. -/
def fvo_TG (r N : ℝ) (q : PathL × (ℝ × ℝ)) : ℝ :=
  sInf {u | u ∈ Icc r N ∧ ((q.1 u).1 ≤ q.2.1 ∨ (q.1 u).2 ≤ q.2.2 ∨ u = N)}

theorem fvo_TG_lsc {r N : ℝ} (hrN : r ≤ N) : LowerSemicontinuous (fvo_TG r N) := by
  refine fvo_lsc_sInf _ r ?_ (fun _ _ hu => hu.1.1)
    (fun _ => ⟨N, ⟨hrN, le_rfl⟩, Or.inr (Or.inr rfl)⟩)
  have h1 : Continuous fun p : (PathL × (ℝ × ℝ)) × ℝ => p.1.1 p.2 :=
    continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)
  exact (isClosed_Icc.preimage continuous_snd).inter
    ((isClosed_le (continuous_fst.comp h1) continuous_fst.snd.fst).union
      ((isClosed_le (continuous_snd.comp h1) continuous_fst.snd.snd).union
        (isClosed_eq continuous_snd continuous_const)))

theorem fvo_T_measurable (r N : ℝ) : Measurable (fun w : PathL => fvo_T r N w) := by
  rcases lt_or_ge N r with h | h
  · have h0 : ∀ w : PathL, fvo_T r N w = 0 := fun w => by
      have : fvo_TS r N w = ∅ :=
        subset_empty_iff.1 fun a ha => by linarith [ha.1.1, ha.1.2]
      rw [fvo_T_eq, this, Real.sInf_empty]
    simp_rw [h0]
    exact measurable_const
  · have hG : Measurable (fvo_TG r N) := (fvo_TG_lsc h).measurable
    have hev : Measurable (fun w : PathL => w (fvo_A r w)) :=
      (continuous_eval (F := PathL) (X := ℝ) (Y := ℝ × ℝ)).measurable.comp
        (measurable_id.prodMk (fvo_A_measurable r))
    exact hG.comp (measurable_id.prodMk hev)

theorem fvo_T_nonneg {r N : ℝ} (hr : 0 ≤ r) (hrN : r ≤ N) (w : PathL) : 0 ≤ fvo_T r N w :=
  hr.trans (fvo_T_mem_Icc hrN w.continuous).1

theorem fvo_T_galmarino {r N : ℝ} (hr : 0 ≤ r) (hrN : r ≤ N) (w w' : PathL) (t : ℝ)
    (h : ∀ s ∈ Icc 0 t, w s = w' s) (hT : fvo_T r N w ≤ t) : fvo_T r N w' ≤ t := by
  have hmem := fvo_T_mem hrN w.continuous
  have hrt : r ≤ t := hmem.1.1.trans hT
  have hA : fvo_A r w = fvo_A r w' := fvo_A_congr (fun s hs => h s ⟨hs.1, hs.2.trans hrt⟩)
  have hAmem := fvo_A_mem_Icc hr w.continuous
  have hwA : w (fvo_A r w) = w' (fvo_A r w') := by
    rw [← hA]; exact h _ ⟨hAmem.1, hAmem.2.trans hrt⟩
  have hwT : w (fvo_T r N w) = w' (fvo_T r N w) := h _ ⟨hr.trans hmem.1.1, hT⟩
  have hmem' : fvo_T r N w ∈ fvo_TS r N w' := by
    obtain ⟨h1, h2⟩ := hmem
    refine ⟨h1, ?_⟩
    rw [← hwT, ← hwA]
    exact h2
  exact (fvo_T_le_of_mem hmem').trans hT

/-! ### `fvo_hit` -/

theorem fvo_crd_continuous (b : Sheffield.Burger) : Continuous (XA.crd b) := by
  cases b <;> first
    | exact (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    | exact (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))

/-- The set whose infimum is `fvo_hit b r L N w`. -/
def fvo_hitS (b : Sheffield.Burger) (r L N : ℝ) (w : ℝ → ℝ × ℝ) : Set ℝ :=
  {u | u ∈ Icc r N ∧ (XA.crd b (w u) ≤ L ∨ u = N)}

theorem fvo_hit_eq (b : Sheffield.Burger) (r L N : ℝ) (w : ℝ → ℝ × ℝ) :
    fvo_hit b r L N w = sInf (fvo_hitS b r L N w) := rfl

theorem fvo_hitS_isClosed (b : Sheffield.Burger) (r L N : ℝ) {w : ℝ → ℝ × ℝ}
    (hw : Continuous w) : IsClosed (fvo_hitS b r L N w) :=
  isClosed_Icc.inter ((isClosed_le ((fvo_crd_continuous b).comp hw) continuous_const).union
    (isClosed_eq continuous_id continuous_const))

theorem fvo_N_mem_hitS (b : Sheffield.Burger) {r N : ℝ} (L : ℝ) (hrN : r ≤ N)
    (w : ℝ → ℝ × ℝ) : N ∈ fvo_hitS b r L N w :=
  ⟨⟨hrN, le_rfl⟩, Or.inr rfl⟩

theorem fvo_hitS_nonempty (b : Sheffield.Burger) {r N : ℝ} (L : ℝ) (hrN : r ≤ N)
    (w : ℝ → ℝ × ℝ) : (fvo_hitS b r L N w).Nonempty :=
  ⟨N, fvo_N_mem_hitS b L hrN w⟩

theorem fvo_hitS_subset (b : Sheffield.Burger) (r L N : ℝ) (w : ℝ → ℝ × ℝ) :
    fvo_hitS b r L N w ⊆ Icc r N := fun _ hu => hu.1

theorem fvo_hit_mem (b : Sheffield.Burger) {r N : ℝ} (L : ℝ) (hrN : r ≤ N) {w : ℝ → ℝ × ℝ}
    (hw : Continuous w) : fvo_hit b r L N w ∈ fvo_hitS b r L N w :=
  (fvo_hitS_isClosed b r L N hw).csInf_mem (fvo_hitS_nonempty b L hrN w) ⟨r, fun _ hu => hu.1.1⟩

theorem fvo_hit_mem_Icc (b : Sheffield.Burger) {r N : ℝ} (L : ℝ) (hrN : r ≤ N)
    {w : ℝ → ℝ × ℝ} (hw : Continuous w) : fvo_hit b r L N w ∈ Icc r N :=
  (fvo_hit_mem b L hrN hw).1

theorem fvo_hit_le_of_mem {b : Sheffield.Burger} {r L N : ℝ} {w : ℝ → ℝ × ℝ} {u : ℝ}
    (hu : u ∈ fvo_hitS b r L N w) : fvo_hit b r L N w ≤ u :=
  csInf_le ⟨r, fun _ hv => hv.1.1⟩ hu

theorem fvo_hit_lsc (b : Sheffield.Burger) {r N : ℝ} (L : ℝ) (hrN : r ≤ N) :
    LowerSemicontinuous (fun w : PathL => fvo_hit b r L N w) := by
  refine fvo_lsc_sInf (fun w : PathL => fvo_hitS b r L N w) r ?_ (fun _ _ hu => hu.1.1)
    (fun w => fvo_hitS_nonempty b L hrN w)
  have h1 : Continuous fun p : PathL × ℝ => p.1 p.2 := continuous_eval
  exact (isClosed_Icc.preimage continuous_snd).inter
    ((isClosed_le ((fvo_crd_continuous b).comp h1) continuous_const).union
      (isClosed_eq continuous_snd continuous_const))

theorem fvo_hit_measurable (b : Sheffield.Burger) (r L N : ℝ) :
    Measurable (fun w : PathL => fvo_hit b r L N w) := by
  rcases lt_or_ge N r with h | h
  · have h0 : ∀ w : PathL, fvo_hit b r L N w = 0 := fun w => by
      have : fvo_hitS b r L N w = ∅ :=
        subset_empty_iff.1 fun a ha => by linarith [ha.1.1, ha.1.2]
      rw [fvo_hit_eq, this, Real.sInf_empty]
    simp_rw [h0]
    exact measurable_const
  · exact (fvo_hit_lsc b L h).measurable

theorem fvo_hit_nonneg (b : Sheffield.Burger) {r L N : ℝ} (hr : 0 ≤ r) (hrN : r ≤ N)
    (w : PathL) : 0 ≤ fvo_hit b r L N w :=
  hr.trans (fvo_hit_mem_Icc b L hrN w.continuous).1

theorem fvo_hit_galmarino (b : Sheffield.Burger) {r L N : ℝ} (hr : 0 ≤ r) (hrN : r ≤ N)
    (w w' : PathL) (t : ℝ) (h : ∀ s ∈ Icc 0 t, w s = w' s) (hT : fvo_hit b r L N w ≤ t) :
    fvo_hit b r L N w' ≤ t := by
  obtain ⟨h1, h2⟩ := fvo_hit_mem b L hrN w.continuous
  have hwT : w (fvo_hit b r L N w) = w' (fvo_hit b r L N w) := h _ ⟨hr.trans h1.1, hT⟩
  have hmem' : fvo_hit b r L N w ∈ fvo_hitS b r L N w' := by
    refine ⟨h1, ?_⟩
    rw [← hwT]
    exact h2
  exact (fvo_hit_le_of_mem hmem').trans hT

end FV
