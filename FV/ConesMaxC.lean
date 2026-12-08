import FV.ConesStab
import FV.ConesExc1
import FV.ConesDisc

/-!
# FV §16: continuum maximal cone intervals (proof of Theorem 1.2, assertion 4)

Source: `source/finite_volume_proof_reviewed.tex` l.5868–5935.

For the excursion path `z` with the pathwise regularity `fvg_Reg z D S`:
* `fvg_mx_P z b c a t`: `t` is a cone time whose interval `[v(t), t]` lies in `(b,c)` and
  contains `a`;
* `fvg_mx_lim`: limits of cone intervals (with a coordinate equality at the ends) along
  uniformly convergent paths are cone intervals with a coordinate equality;
* `fvg_mx_max`: for `0 < b < a < c < 2` in `D` there is a largest such `t = T*`, with
  `v(T*) < a < T*`; `fvg_mx_unique`: `T*` is the unique maximal cone interval
  (`fvg_MaxCT`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

/-- `t` is a cone time with `[v(t), t] ⊆ (b,c)` containing `a`. -/
def fvg_mx_P (z : ℝ → ℝ × ℝ) (b c a t : ℝ) : Prop :=
  fvg_IsCT z t ∧ b < fvg_v z t ∧ t < c ∧ fvg_v z t ≤ a ∧ a ≤ t

/-- Product of the coordinate differences (zero iff one coordinate agrees at `V` and `T`). -/
def fvg_mx_pr (y : ℝ → ℝ × ℝ) (V T : ℝ) : ℝ := ((y V).1 - (y T).1) * ((y V).2 - (y T).2)

lemma fvg_mx_bdd (z : ℝ → ℝ × ℝ) (t : ℝ) : BddBelow {s | 0 ≤ s ∧ s ≤ t ∧ fvg_Cone z s t} :=
  ⟨0, fun _ h => h.1⟩

lemma fvg_mx_v_le {z : ℝ → ℝ × ℝ} {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (hc : fvg_Cone z s t) :
    fvg_v z t ≤ s := csInf_le (fvg_mx_bdd z t) ⟨hs0, hst, hc⟩

lemma fvg_mx_v_lt {z : ℝ → ℝ × ℝ} {t : ℝ} (ht : fvg_IsCT z t) :
    fvg_v z t < t ∧ 0 ≤ fvg_v z t := by
  obtain ⟨-, s, hs0, hst, hc⟩ := ht
  exact ⟨(fvg_mx_v_le hs0 hst.le hc).trans_lt hst,
    le_csInf ⟨s, hs0, hst.le, hc⟩ fun _ h => h.1⟩

lemma fvg_mx_cone_v {z : ℝ → ℝ × ℝ} (hz : Continuous z) {t : ℝ} (ht : fvg_IsCT z t) :
    fvg_Cone z (fvg_v z t) t := by
  obtain ⟨hvt, -⟩ := fvg_mx_v_lt ht
  have hsub : Ioc (fvg_v z t) t ⊆ {r | z t ≤ z r} := fun r hr =>
    fvg_st_cone_of_v z ht.1.le hr.1 hr.2
  have hcl : closure (Ioc (fvg_v z t) t) ⊆ {r | z t ≤ z r} :=
    closure_minimal hsub (isClosed_le continuous_const hz)
  rw [closure_Ioc hvt.ne] at hcl
  exact fun r hr => hcl hr

lemma fvg_mx_pr_v {z : ℝ → ℝ × ℝ} (hz : Continuous z) {t : ℝ} (ht : fvg_IsCT z t)
    (hv : 0 < fvg_v z t) : fvg_mx_pr z (fvg_v z t) t = 0 := by
  have ht0 : 0 ≤ t := ht.1.le
  have hle := Prod.le_def.mp (fvg_mx_cone_v hz ht (fvg_v z t) ⟨le_rfl, (fvg_mx_v_lt ht).1.le⟩)
  have hv' := fvg_st_v_eq z ht0
  unfold fvg_mx_pr
  rcases max_choice (fvg_a z .H t) (fvg_a z .C t) with h | h
  · rw [h] at hv'
    have := fvg_st_a_crd hz .H ht0 (by rw [← hv']; exact hv)
    rw [← hv'] at this
    have e : (z (fvg_v z t)).1 = (z t).1 := le_antisymm this hle.1
    rw [e, sub_self, zero_mul]
  · rw [h] at hv'
    have := fvg_st_a_crd hz .C ht0 (by rw [← hv']; exact hv)
    rw [← hv'] at this
    have e : (z (fvg_v z t)).2 = (z t).2 := le_antisymm this hle.2
    rw [e, sub_self, mul_zero]

section Reg

variable {z : ℝ → ℝ × ℝ} {D : Set ℝ} {S : Set (ℝ × ℝ)}

lemma fvg_mx_notCT (hR : fvg_Reg z D S) {q V : ℝ} (hq : q ∈ D) (hq0 : 0 < q) (hq2 : q < 2)
    (hVq : V < q) (hc : fvg_Cone z V q) : False := by
  obtain ⟨s, hs, h⟩ := hR.notCT q hq hq0 hq2 (q - V) (by linarith)
  have := Prod.le_def.mp (hc s ⟨by linarith [hs.1], hs.2.le⟩)
  linarith [this.1, h.1]

lemma fvg_mx_recD (hR : fvg_Reg z D S) {q T : ℝ} (hq : q ∈ D) (hq0 : 0 < q) (hq2 : q < 2)
    (hqT : q < T) (hc : fvg_Cone z q T) (he : fvg_mx_pr z q T = 0) : False := by
  obtain ⟨t, ht, hrec⟩ := hR.recD q hq hq0 hq2 (T - q) (by linarith)
  have h1 := hrec q ⟨le_rfl, ht.1⟩
  have h2 := Prod.le_def.mp (hc t ⟨ht.1.le, by linarith [ht.2]⟩)
  unfold fvg_mx_pr at he
  rcases mul_eq_zero.1 he with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma fvg_mx_vcand (hR : fvg_Reg z D S) {V T : ℝ} (hV0 : 0 < V) (hVT : V < T) (hT2 : T < 2)
    (hc : fvg_Cone z V T) (he : fvg_mx_pr z V T = 0) : fvg_v z T = V := by
  refine le_antisymm (fvg_mx_v_le hV0.le hVT.le hc) (not_lt.1 fun hlt => ?_)
  have hv0 : 0 ≤ fvg_v z T := le_csInf ⟨V, hV0.le, hVT.le, hc⟩ (fun _ h => h.1)
  set s := (fvg_v z T + V) / 2
  have hcs : fvg_Cone z s T := fun r hr =>
    fvg_st_cone_of_v z (by linarith) (by simp only [s] at hr; linarith [hr.1]) hr.2
  obtain ⟨hst, -⟩ := hR.strict s T (by simp only [s]; linarith) (by simp only [s]; linarith)
    hT2 hcs
  have := hst V ⟨by simp only [s]; linarith, hVT⟩
  unfold fvg_mx_pr at he
  rcases mul_eq_zero.1 he with h | h <;> linarith [this.1, this.2]

end Reg

/-- **Limits of cone intervals** along uniformly convergent paths. -/
lemma fvg_mx_lim {z : ℝ → ℝ × ℝ} (hz : Continuous z) {y : ℕ → ℝ → ℝ × ℝ}
    (hconv : ∀ ε > 0, ∀ᶠ k in atTop, ∀ s ∈ Icc (0 : ℝ) 2, dist (y k s) (z s) < ε)
    {V T : ℕ → ℝ} {V0 T0 : ℝ} (hV : Tendsto V atTop (𝓝 V0)) (hT : Tendsto T atTop (𝓝 T0))
    (hVT : ∀ k, V k ≤ T k) (h0 : ∀ k, 0 ≤ V k) (h2 : ∀ k, T k ≤ 2)
    (hc : ∀ k, fvg_Cone (y k) (V k) (T k)) (he : ∀ k, fvg_mx_pr (y k) (V k) (T k) = 0) :
    fvg_Cone z V0 T0 ∧ fvg_mx_pr z V0 T0 = 0 := by
  have cv : ∀ (p : ℕ → ℝ) (p0 : ℝ), Tendsto p atTop (𝓝 p0) → (∀ k, p k ∈ Icc (0 : ℝ) 2) →
      Tendsto (fun k => y k (p k)) atTop (𝓝 (z p0)) := fun p p0 hp hp2 =>
    fvg_st_conv hz hconv tendsto_id hp (Eventually.of_forall hp2)
  have hVm : ∀ k, V k ∈ Icc (0 : ℝ) 2 := fun k => ⟨h0 k, (hVT k).trans (h2 k)⟩
  have hTm : ∀ k, T k ∈ Icc (0 : ℝ) 2 := fun k => ⟨(h0 k).trans (hVT k), h2 k⟩
  have hVy := cv V V0 hV hVm
  have hTy := cv T T0 hT hTm
  refine ⟨fun r hr => ?_, ?_⟩
  · set p : ℕ → ℝ := fun k => max (V k) (min r (T k))
    have hp : Tendsto p atTop (𝓝 (max V0 (min r T0))) :=
      hV.max (tendsto_const_nhds.min hT)
    rw [min_eq_left hr.2, max_eq_right hr.1] at hp
    have hpm : ∀ k, p k ∈ Icc (V k) (T k) := fun k =>
      ⟨le_max_left _ _, max_le (hVT k) (min_le_right _ _)⟩
    have hpy := cv p r hp fun k => ⟨(hVm k).1.trans (hpm k).1, (hpm k).2.trans (h2 k)⟩
    exact le_of_tendsto_of_tendsto' hTy hpy fun k => hc k (p k) (hpm k)
  · have hl : Tendsto (fun k => fvg_mx_pr (y k) (V k) (T k)) atTop (𝓝 (fvg_mx_pr z V0 T0)) :=
      ((hVy.fst_nhds.sub hTy.fst_nhds).mul (hVy.snd_nhds.sub hTy.snd_nhds))
    simp only [he] at hl
    exact (tendsto_nhds_unique tendsto_const_nhds hl).symm

section Reg

variable {z : ℝ → ℝ × ℝ} {D : Set ℝ} {S : Set (ℝ × ℝ)}

lemma fvg_mx_lim_const (hz : Continuous z) {V T : ℕ → ℝ} {V0 T0 : ℝ}
    (hV : Tendsto V atTop (𝓝 V0)) (hT : Tendsto T atTop (𝓝 T0))
    (hVT : ∀ k, V k ≤ T k) (h0 : ∀ k, 0 ≤ V k) (h2 : ∀ k, T k ≤ 2)
    (hc : ∀ k, fvg_Cone z (V k) (T k)) (he : ∀ k, fvg_mx_pr z (V k) (T k) = 0) :
    fvg_Cone z V0 T0 ∧ fvg_mx_pr z V0 T0 = 0 :=
  fvg_mx_lim (y := fun _ => z) hz (fun ε hε => Eventually.of_forall fun _ s _ => by
    rw [dist_self]; exact hε) hV hT hVT h0 h2 hc he

lemma fvg_mx_exists (hR : fvg_Reg z D S) {b c a : ℝ} (ha : a ∈ D) (hb0 : 0 < b)
    (hba : b < a) (hac : a < c) (hc2 : c < 2) : ∃ t, fvg_mx_P z b c a t := by
  obtain ⟨s₁, hs₁, h₁⟩ := hR.notCT a ha (by linarith) (by linarith) (a - b) (by linarith)
  have hev : ∀ᶠ t in 𝓝 a, (z s₁).1 < (z t).1 :=
    ((continuous_fst.comp hR.cont).tendsto a).eventually (lt_mem_nhds h₁.1)
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨t₀, ht₀, hrec⟩ := hR.recD a ha (by linarith) (by linarith) (min ε₂ (c - a))
    (lt_min hε₂ (by linarith))
  have hcone : fvg_Cone z a t₀ := by
    intro r hr
    rcases hr.2.lt_or_eq with h | h
    · have := hrec r ⟨hr.1, h⟩; exact Prod.le_def.mpr ⟨this.1.le, this.2.le⟩
    · rw [h]
  have hct : fvg_IsCT z t₀ := ⟨by linarith [ht₀.1], a, by linarith, ht₀.1, hcone⟩
  refine ⟨t₀, hct, ?_, by linarith [ht₀.2, min_le_right ε₂ (c - a)],
    fvg_mx_v_le (by linarith) ht₀.1.le hcone, ht₀.1.le⟩
  by_contra hle
  push Not at hle
  have h1 := Prod.le_def.mp (fvg_mx_cone_v hR.cont hct s₁ ⟨by linarith [hs₁.1], by
    linarith [hs₁.2, ht₀.1]⟩)
  have h2 := hball (y := t₀) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht₀.1, ht₀.2, min_le_left ε₂ (c - a)])
  linarith [h1.1]

/-- **The largest cone interval in `(b,c)` containing `a`** (`0 < b < a < c < 2` in `D`). -/
lemma fvg_mx_max (hR : fvg_Reg z D S) {b c a : ℝ} (hb : b ∈ D) (hc : c ∈ D) (ha : a ∈ D)
    (hb0 : 0 < b) (hba : b < a) (hac : a < c) (hc2 : c < 2) :
    ∃ T, fvg_mx_P z b c a T ∧ (∀ t, fvg_mx_P z b c a t → t ≤ T) ∧ fvg_v z T < a ∧ a < T := by
  obtain ⟨t₀, ht₀⟩ := fvg_mx_exists hR ha hb0 hba hac hc2
  set A := {t | fvg_mx_P z b c a t}
  have hne : A.Nonempty := ⟨t₀, ht₀⟩
  have hbdd : BddAbove A := ⟨c, fun t ht => ht.2.2.1.le⟩
  obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sSup hne hbdd
  set T := sSup A
  have hVm : ∀ k, fvg_v z (u k) ∈ Icc b a := fun k => ⟨(huA k).2.1.le, (huA k).2.2.2.1⟩
  obtain ⟨V', hV', φ, hφ, hVφ⟩ := isCompact_Icc.tendsto_subseq hVm
  have hlim := fvg_mx_lim_const hR.cont hVφ (hu.comp hφ.tendsto_atTop)
    (fun k => (fvg_mx_v_lt (huA (φ k)).1).1.le) (fun k => (fvg_mx_v_lt (huA (φ k)).1).2)
    (fun k => by show u (φ k) ≤ 2; linarith [(huA (φ k)).2.2.1]) (fun k => fvg_mx_cone_v hR.cont (huA (φ k)).1)
    (fun k => fvg_mx_pr_v hR.cont (huA (φ k)).1 (by linarith [(huA (φ k)).2.1]))
  obtain ⟨hcV, heV⟩ := hlim
  have hT0 : t₀ ≤ T := le_csSup hbdd ht₀
  have haT : a < T := by
    rcases ht₀.2.2.2.2.lt_or_eq with h | h
    · linarith
    · exfalso
      exact fvg_mx_notCT hR ha (by linarith) (by linarith)
        (by rw [h]; exact (fvg_mx_v_lt ht₀.1).1) (by rw [h]; exact fvg_mx_cone_v hR.cont ht₀.1)
  have hbV : b < V' := by
    rcases hV'.1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hcV heV
      exact fvg_mx_recD hR hb hb0 (by linarith) (by linarith) hcV heV
  have hTc : T < c := by
    rcases (csSup_le hne fun t ht => ht.2.2.1.le : T ≤ c).lt_or_eq with h | h
    · exact h
    · exfalso; rw [show T = c from h] at hcV
      exact fvg_mx_notCT hR hc (by linarith) hc2 (by linarith [hV'.2]) hcV
  have hvT := fvg_mx_vcand hR (by linarith) (by linarith [hV'.2]) (by linarith) hcV heV
  have hP : fvg_mx_P z b c a T := ⟨⟨by linarith, V', by linarith, by linarith [hV'.2], hcV⟩,
    by rw [hvT]; exact hbV, hTc, by rw [hvT]; exact hV'.2, haT.le⟩
  refine ⟨T, hP, fun t ht => le_csSup hbdd ht, ?_, haT⟩
  rw [hvT]
  rcases hV'.2.lt_or_eq with h | h
  · exact h
  · exfalso; rw [h] at hcV heV
    exact fvg_mx_recD hR ha (by linarith) (by linarith) haT hcV heV

lemma fvg_mx_maxCT_iff {z : ℝ → ℝ × ℝ} {b c a t : ℝ} :
    fvg_MaxCT z b c a t ↔ fvg_mx_P z b c a t ∧
      ¬ ∃ t', fvg_mx_P z b c a t' ∧ fvg_v z t' < fvg_v z t ∧ t < t' := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h3, h4, h5⟩, fun ⟨t', ⟨g1, g2, g3, _, _⟩, g6, g7⟩ =>
      h6 ⟨t', g1, g2, g3, g6, g7⟩⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, h5, fun ⟨t', g1, g2, g3, g6, g7⟩ =>
      h6 ⟨t', ⟨g1, g2, g3, by linarith, by linarith⟩, g6, g7⟩⟩

lemma fvg_mx_maxCT_congr {z : ℝ → ℝ × ℝ} {b c b' c' a : ℝ}
    (h : ∀ t, fvg_mx_P z b c a t ↔ fvg_mx_P z b' c' a t) (t : ℝ) :
    fvg_MaxCT z b c a t ↔ fvg_MaxCT z b' c' a t := by
  rw [fvg_mx_maxCT_iff, fvg_mx_maxCT_iff]
  simp only [h]

/-- The largest interval is the unique maximal cone interval. -/
lemma fvg_mx_unique (hR : fvg_Reg z D S) {b c a T : ℝ} (hb0 : 0 < b) (hc2 : c < 2)
    (hP : fvg_mx_P z b c a T) (hmax : ∀ t, fvg_mx_P z b c a t → t ≤ T) (hva : fvg_v z T < a)
    (t : ℝ) : fvg_MaxCT z b c a t ↔ t = T := by
  rw [fvg_mx_maxCT_iff]
  constructor
  · rintro ⟨ht, hn⟩
    refine le_antisymm (hmax t ht) (not_lt.1 fun hlt => ?_)
    rcases lt_or_ge (fvg_v z T) (fvg_v z t) with h | h
    · exact hn ⟨T, hP, h, hlt⟩
    · have hvT0 : 0 < fvg_v z T := by linarith [hP.2.1]
      have hc1 := Prod.le_def.mp (fvg_mx_cone_v hR.cont ht.1 (fvg_v z T) ⟨h, by
        linarith [ht.2.2.2.2]⟩)
      obtain ⟨hst, -⟩ := hR.strict (fvg_v z T) T hvT0 (fvg_mx_v_lt hP.1).1
        (by linarith [hP.2.2.1]) (fvg_mx_cone_v hR.cont hP.1)
      have h2 := hst t ⟨by linarith [ht.2.2.2.2], hlt⟩
      have he := fvg_mx_pr_v hR.cont hP.1 hvT0
      unfold fvg_mx_pr at he
      rcases mul_eq_zero.1 he with e | e <;> linarith [hc1.1, hc1.2, h2.1, h2.2]
  · rintro rfl
    exact ⟨hP, fun ⟨t', ht', _, hlt⟩ => absurd (hmax t' ht') (not_le.2 hlt)⟩

end Reg

end FV
