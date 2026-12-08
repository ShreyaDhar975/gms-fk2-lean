import Mathlib

/-!
# FV §3 (results 12, 13): deterministic cores

* `fvn_nearFull_fwd_det`, `fvn_nearFull_bwd_det`: the pathwise part of the proof of
  Proposition `prop:blc-near-full` (tex l.1145–1194). From cone origins `a_j → 0` whose weak
  forward cone intervals reach `1/2`, positivity on `(0,1)`, `z(1) = 0`, cone strictness and
  non-return on `(0,1)`, we get strict forward cone intervals `[a,b]` with `a < ε`, `b > 1 - ε`.
* `fvn_cone_extend`: the deterministic step "`G_T` and `G_δ` agree" in the proof of Lemma
  `lem:blc-entrance-cones` (tex l.1133–1140).

Vectors in `ℝ × ℝ` are ordered coordinatewise (Mathlib's product order).
-/

open Set Filter Topology

noncomputable section

namespace FV

/-- `[a,b]` is a **strict forward cone interval** of `z` (`eq:blc-forward`):
`z(b) - z(a) ∈ ∂D ∖ {0}` and `z(s) - z(a) ∈ (0,∞)²` for `a < s < b`. -/
def fvn_StrictFwd (z : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  a < b ∧ (∀ s ∈ Ioo a b, (z a).1 < (z s).1 ∧ (z a).2 < (z s).2) ∧ z a ≤ z b ∧
    ((z b).1 = (z a).1 ∨ (z b).2 = (z a).2) ∧ z b ≠ z a

/-- `[a,b]` is a **strict backward cone interval** of `z` (vertex at time `b`):
`z(a) - z(b) ∈ ∂D ∖ {0}` and `z(s) - z(b) ∈ (0,∞)²` for `a < s < b`. -/
def fvn_StrictBwd (z : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  a < b ∧ (∀ s ∈ Ioo a b, (z b).1 < (z s).1 ∧ (z b).2 < (z s).2) ∧ z b ≤ z a ∧
    ((z a).1 = (z b).1 ∨ (z a).2 = (z b).2) ∧ z a ≠ z b

/-- A continuous path with positive coordinates on a compact interval has a positive lower
bound for both coordinates there. -/
lemma fvn_min_pos {z : ℝ → ℝ × ℝ} (hz : Continuous z) {c d : ℝ}
    (hpos : ∀ s ∈ Icc c d, 0 < (z s).1 ∧ 0 < (z s).2) :
    ∃ m > 0, ∀ s ∈ Icc c d, m ≤ (z s).1 ∧ m ≤ (z s).2 := by
  rcases (Icc c d).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  have hf : Continuous fun s => min (z s).1 (z s).2 :=
    (continuous_fst.comp hz).min (continuous_snd.comp hz)
  obtain ⟨s0, hs0, hmin⟩ := isCompact_Icc.exists_isMinOn h hf.continuousOn
  refine ⟨min (z s0).1 (z s0).2, lt_min (hpos s0 hs0).1 (hpos s0 hs0).2, fun s hs => ?_⟩
  have := hmin hs
  simp only [mem_ofPred_eq] at this
  exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩

/-- **Deterministic core of Proposition `prop:blc-near-full` (forward part).** -/
theorem fvn_nearFull_fwd_det {z : ℝ → ℝ × ℝ} (hz : Continuous z) (h0 : z 0 = 0) (h1 : z 1 = 0)
    (hD : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (z s).1 ∧ 0 < (z s).2)
    (hstrict : ∀ a b, 0 < a → a < b → b < 1 → (∀ s ∈ Icc a b, z a ≤ z s) →
      ∀ s ∈ Ioo a b, (z a).1 < (z s).1 ∧ (z a).2 < (z s).2)
    (hnr : ∀ a b, 0 < a → a < b → b < 1 → (∀ s ∈ Icc a b, z a ≤ z s) → z b ≠ z a)
    {aj : ℕ → ℝ} (haj0 : ∀ j, 0 < aj j) (hajt : Tendsto aj atTop (𝓝 0))
    (hcone : ∀ j, ∀ s ∈ Icc (aj j) (1 / 2), z (aj j) ≤ z s) :
    ∀ ε > 0, ∃ a b, 0 < a ∧ a < ε ∧ 1 - ε < b ∧ b < 1 ∧ fvn_StrictFwd z a b := by
  intro ε hε
  set e := min ε (1 / 4) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have he4 : e ≤ 1 / 4 := min_le_right _ _
  obtain ⟨m, hm, hmz⟩ := fvn_min_pos hz (c := 1 / 2) (d := 1 - e)
    (fun s hs => hD s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hza : Tendsto (fun j => z (aj j)) atTop (𝓝 0) := by
    have := (hz.tendsto 0).comp hajt; rwa [h0] at this
  have ev1 : ∀ᶠ j in atTop, (z (aj j)).1 < m :=
    ((continuous_fst.tendsto _).comp hza) (Iio_mem_nhds (by simpa using hm))
  have ev2 : ∀ᶠ j in atTop, (z (aj j)).2 < m :=
    ((continuous_snd.tendsto _).comp hza) (Iio_mem_nhds (by simpa using hm))
  have ev3 : ∀ᶠ j in atTop, aj j < e := hajt (Iio_mem_nhds he0)
  obtain ⟨j, hj1, hj2, hj3⟩ := (ev1.and (ev2.and ev3)).exists
  set a := aj j with ha
  set x := z a with hx
  have ha0 : 0 < a := haj0 j
  -- the set of good right endpoints and its supremum
  set S : Set ℝ := {t | t ∈ Icc a 1 ∧ ∀ s ∈ Icc a t, x ≤ z s} with hS
  have hgood : ∀ s ∈ Icc a (1 - e), x ≤ z s := by
    intro s hs
    by_cases hs2 : s ≤ 1 / 2
    · exact hcone j s ⟨hs.1, hs2⟩
    · have := hmz s ⟨by linarith, hs.2⟩
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hmemS : 1 - e ∈ S := ⟨⟨by linarith, by linarith⟩, hgood⟩
  have hbdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  set b := sSup S with hb
  have hb1 : b ≤ 1 := csSup_le ⟨_, hmemS⟩ fun t ht => ht.1.2
  have hbe : 1 - e ≤ b := le_csSup hbdd hmemS
  have hab : a < b := by linarith
  have hC : IsClosed {s | x ≤ z s} := isClosed_le continuous_const hz
  have hIco : Ico a b ⊆ {s | x ≤ z s} := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup ⟨_, hmemS⟩ hs.2
    exact ht.2 s ⟨hs.1, hst.le⟩
  have hIcc : ∀ s ∈ Icc a b, x ≤ z s := by
    intro s hs
    have : Icc a b ⊆ {s | x ≤ z s} := by
      rw [← closure_Ico hab.ne]; exact closure_minimal hIco hC
    exact this hs
  have hxpos := hD a ⟨ha0, by linarith⟩
  have hb1' : b < 1 := by
    rcases hb1.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hIcc 1 ⟨by linarith, h.ge⟩
      rw [h1] at this
      exact absurd this.1 (not_le.2 hxpos.1)
  -- at `b` one coordinate returns to the level of `x`
  have hbd : (z b).1 ≤ x.1 ∨ (z b).2 ≤ x.2 := by
    by_contra hcon
    push Not at hcon
    have hU : IsOpen {s | x.1 < (z s).1 ∧ x.2 < (z s).2} :=
      (isOpen_lt continuous_const (continuous_fst.comp hz)).inter
        (isOpen_lt continuous_const (continuous_snd.comp hz))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU b hcon
    set t := min (b + δ / 2) 1 with htdef
    have htb : b < t := lt_min (by linarith) hb1'
    have htS : t ∈ S := by
      refine ⟨⟨by linarith, min_le_right _ _⟩, fun s hs => ?_⟩
      by_cases hsb : s ≤ b
      · exact hIcc s ⟨hs.1, hsb⟩
      · push Not at hsb
        have hsball : s ∈ Metric.ball b δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
          linarith [hs.2, min_le_left (b + δ / 2) 1]
        have := hball hsball
        exact ⟨this.1.le, this.2.le⟩
    exact absurd (le_csSup hbdd htS) (not_le.2 htb)
  have hxb : x ≤ z b := hIcc b ⟨hab.le, le_rfl⟩
  have hbeq : (z b).1 = x.1 ∨ (z b).2 = x.2 := by
    rcases hbd with h | h
    · exact Or.inl (le_antisymm h hxb.1)
    · exact Or.inr (le_antisymm h hxb.2)
  have hbe' : 1 - e < b := by
    rcases hbe.lt_or_eq with h | h
    · exact h
    · exfalso
      have hm' := hmz b ⟨by linarith, h.ge⟩
      rcases hbeq with h' | h'
      · linarith [hm'.1]
      · linarith [hm'.2]
  refine ⟨a, b, ha0, by linarith, by linarith, hb1', hab,
    hstrict a b ha0 hab hb1' hIcc, hxb, hbeq, hnr a b ha0 hab hb1' hIcc⟩

/-- **Deterministic core of Proposition `prop:blc-near-full` (backward part)**, by applying the
forward part to the reversed path `t ↦ z(1 - t)`. -/
theorem fvn_nearFull_bwd_det {z : ℝ → ℝ × ℝ} (hz : Continuous z) (h0 : z 0 = 0) (h1 : z 1 = 0)
    (hD : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (z s).1 ∧ 0 < (z s).2)
    (hstrict : ∀ a b, 0 < a → a < b → b < 1 → (∀ s ∈ Icc a b, z b ≤ z s) →
      ∀ s ∈ Ioo a b, (z b).1 < (z s).1 ∧ (z b).2 < (z s).2)
    (hnr : ∀ a b, 0 < a → a < b → b < 1 → (∀ s ∈ Icc a b, z b ≤ z s) → z a ≠ z b)
    {bj : ℕ → ℝ} (hbj1 : ∀ j, bj j < 1) (hbjt : Tendsto bj atTop (𝓝 1))
    (hcone : ∀ j, ∀ s ∈ Icc (1 / 2) (bj j), z (bj j) ≤ z s) :
    ∀ ε > 0, ∃ a b, 0 < a ∧ a < ε ∧ 1 - ε < b ∧ b < 1 ∧ fvn_StrictBwd z a b := by
  intro ε hε
  set w : ℝ → ℝ × ℝ := fun t => z (1 - t) with hw
  have hwc : Continuous w := hz.comp (continuous_const.sub continuous_id)
  have hcomp : ∀ t : ℝ, 1 - (1 - t) = t := fun t => by ring
  obtain ⟨a, b, ha0, haε, hbε, hb1, hab, hin, hle, heq, hne⟩ :=
    fvn_nearFull_fwd_det (z := w) hwc (by simp [hw, h1]) (by simp [hw, h0])
      (fun s hs => hD (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (fun a b ha hab hb hc s hs => by
        have := hstrict (1 - b) (1 - a) (by linarith) (by linarith) (by linarith)
          (fun s hs => by have := hc (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
                          simpa [hw, hcomp] using this) (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simpa [hw, hcomp] using this)
      (fun a b ha hab hb hc => by
        have := hnr (1 - b) (1 - a) (by linarith) (by linarith) (by linarith)
          (fun s hs => by have := hc (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
                          simpa [hw, hcomp] using this)
        simpa [hw, hcomp] using this)
      (aj := fun j => 1 - bj j) (fun j => by linarith [hbj1 j])
      (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hbjt)
      (fun j s hs => by
        have := hcone j (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simpa [hw, hcomp] using this) ε hε
  refine ⟨1 - b, 1 - a, by linarith, by linarith, by linarith, by linarith,
    ⟨by linarith, fun s hs => ?_, by simpa [hw] using hle, by simpa [hw] using heq,
      by simpa [hw] using hne⟩⟩
  have := hin (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa [hw, hcomp] using this

/-- **Deterministic step of Lemma `lem:blc-entrance-cones`** (`G_δ ⊆ G_T`): if `w(0) = 0`,
`w` has positive coordinates on `(0,∞)`, and cone origins `a_j → 0` have weak forward cone
intervals reaching `δ`, then a tail of them reaches `T`. -/
theorem fvn_cone_extend {w : ℝ → ℝ × ℝ} (hw : Continuous w) (h0 : w 0 = 0)
    (hD : ∀ t > 0, 0 < (w t).1 ∧ 0 < (w t).2) {δ T : ℝ} (hδ : 0 < δ)
    {aj : ℕ → ℝ} (hajt : Tendsto aj atTop (𝓝 0))
    (hcone : ∀ j, ∀ s ∈ Icc (aj j) δ, w (aj j) ≤ w s) :
    ∃ N : ℕ, ∀ j, N ≤ j → ∀ s ∈ Icc (aj j) T, w (aj j) ≤ w s := by
  obtain ⟨m, hm, hmz⟩ := fvn_min_pos hw (c := δ) (d := T)
    (fun s hs => hD s (lt_of_lt_of_le hδ hs.1))
  have hza : Tendsto (fun j => w (aj j)) atTop (𝓝 0) := by
    have := (hw.tendsto 0).comp hajt; rwa [h0] at this
  have ev1 : ∀ᶠ j in atTop, (w (aj j)).1 < m :=
    ((continuous_fst.tendsto _).comp hza) (Iio_mem_nhds (by simpa using hm))
  have ev2 : ∀ᶠ j in atTop, (w (aj j)).2 < m :=
    ((continuous_snd.tendsto _).comp hza) (Iio_mem_nhds (by simpa using hm))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨N, fun j hj s hs => ?_⟩
  by_cases hsδ : s ≤ δ
  · exact hcone j s ⟨hs.1, hsδ⟩
  · push Not at hsδ
    have := hmz s ⟨hsδ.le, hs.2⟩
    exact ⟨by linarith [(hN j hj).1, this.1], by linarith [(hN j hj).2, this.2]⟩

end FV
