import FV.OuterArcDefs

/-!
# FV Lemma 23 (`lem:outer-positive-arc`): the deterministic parts

Source: `source/finite_volume_proof_reviewed.tex`, l.2444-2600.

All statements are deterministic, about a continuous path `Z = (U, V) : ℝ → ℝ × ℝ` satisfying
* `fvo_StrictCone Z`: weak cone inequalities are strict inside `(v_Z(t), t)`;
* `fvo_LowInf Z`: both coordinates have `liminf = -∞` at `-∞` (so `coneSet` is bounded below);
* (for the positive arc) the conclusion of Lemma 22 for all the reversed processes
  `W^q(s) = Z(q - s) - Z(q)`, `q ∈ ℚ`;
* (for existence) `fvo_HitRecords Z`, the stopping-time form of Lemma 10 at the capped hitting
  times `fvo_hit b r L N Z`.
No GMS lemma with a cone-regularity hypothesis is used.

Main results:
* `fvo_posArc_det`: for every maximal proper cone interval `[v, i]` of a parent `[a, b]`
  (`a = v_Z(σ)`, `b = σ`), some `s ∈ (a, v)` has `Z(s) < Z(v)` in both coordinates (first part
  of the proof of Lemma 23, giving `eq:outer-positive-arc`).
* `fvo_exists_det`: a hamburger-direction parent (`¬ IsLeftConeTime Z σ`) surrounding `0`, which
  is the first root cone time after `τ < σ`, contains an outward (`u_Z(t) < v_Z(σ)`) maximal
  proper cone time `t`, itself in the hamburger direction (second part of the proof).
* `fvo_exists_det'`: the cheeseburger version, by swapping the coordinates.

Auxiliary: `fvo_CI Z w t` says `[w, t]` is a (backward) cone interval with strict interior;
`fvo_ci_vZ` / `fvo_vZ_eq` identify it with `[v_Z(t), t]`; `fvo_fwd_iff` translates forward
cone intervals of `W^q` into backward cone intervals of `Z`.
-/

open Set Filter Topology

noncomputable section

namespace FV

open GMS GMS.LP

variable {Z : ℝ → ℝ × ℝ}

/-! ### Basic boundary lemmas -/

lemma fvo_bdd (hL : fvo_LowInf Z) (t : ℝ) : BddBelow (coneSet Z t) := by
  obtain ⟨s, hs, hU⟩ := hL.1 (Z t).1 t
  exact ⟨s, fun t' ht' => (lt_of_mem_coneSet_fst hs hU ht').le⟩

/-- `[w, t]` is a backward cone interval with strict interior and a boundary equality at `w`. -/
def fvo_CI (Z : ℝ → ℝ × ℝ) (w t : ℝ) : Prop :=
  w < t ∧ (∀ y ∈ Ioo w t, (Z t).1 < (Z y).1 ∧ (Z t).2 < (Z y).2) ∧
    (Z t).1 ≤ (Z w).1 ∧ (Z t).2 ≤ (Z w).2 ∧ ((Z w).1 = (Z t).1 ∨ (Z w).2 = (Z t).2)

lemma fvo_ci_vZ (hZ : Continuous Z) (hS : fvo_StrictCone Z) (hL : fvo_LowInf Z) {t : ℝ}
    (ht : IsConeTime Z t) : fvo_CI Z (vZ Z t) t := by
  have hb := fvo_bdd hL t
  have hin := inCone_Icc_vZ hZ ht hb (vZ Z t) ⟨le_rfl, (vZ_lt ht hb).le⟩
  exact ⟨vZ_lt ht hb, hS t ht, hin.1, hin.2, vZ_boundary hZ ht hb⟩

lemma fvo_vZ_eq (hS : fvo_StrictCone Z) (hL : fvo_LowInf Z) {w t : ℝ} (h : fvo_CI Z w t) :
    IsConeTime Z t ∧ vZ Z t = w := by
  obtain ⟨hwt, hint, h1, h2, heq⟩ := h
  have hmem : w ∈ coneSet Z t := by
    refine ⟨hwt, fun s hs => ?_⟩
    rcases eq_or_lt_of_le hs.1 with h | hs1
    · rw [← h]; exact ⟨h1, h2⟩
    rcases eq_or_lt_of_le hs.2 with h | hs2
    · rw [h]; exact ⟨le_rfl, le_rfl⟩
    exact ⟨(hint s ⟨hs1, hs2⟩).1.le, (hint s ⟨hs1, hs2⟩).2.le⟩
  have hct : IsConeTime Z t := ⟨w, hmem⟩
  refine ⟨hct, le_antisymm (csInf_le (fvo_bdd hL t) hmem) ?_⟩
  by_contra hlt
  push Not at hlt
  have := hS t hct w ⟨hlt, hwt⟩
  rcases heq with h | h
  · exact absurd h (ne_of_gt this.1)
  · exact absurd h (ne_of_gt this.2)

/-- Forward cone intervals of the reversed process are backward cone intervals of `Z`. -/
lemma fvo_fwd_iff {W : ℝ → ℝ × ℝ} {q s t : ℝ} (hW : ∀ x, 0 ≤ x → W x = Z (q - x) - Z q)
    (hs : 0 ≤ s) : fvo_FwdCone W s t ↔ fvo_CI Z (q - t) (q - s) := by
  unfold fvo_FwdCone fvo_CI
  constructor
  · rintro ⟨hst, hint, h1, h2, heq⟩
    have ht : 0 ≤ t := hs.trans hst.le
    rw [hW s hs, hW t ht] at h1 h2 heq
    simp only [Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right, sub_left_inj] at h1 h2 heq
    refine ⟨by linarith, fun y hy => ?_, h1, h2, heq⟩
    have hu : q - y ∈ Ioo s t := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have := hint (q - y) hu
    rw [hW s hs, hW (q - y) (by linarith [hu.1])] at this
    simpa only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right, sub_sub_cancel] using this
  · rintro ⟨hst, hint, h1, h2, heq⟩
    have hst' : s < t := by linarith
    have ht : 0 ≤ t := hs.trans hst'.le
    refine ⟨hst', fun u hu => ?_, ?_⟩
    · have := hint (q - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [hW s hs, hW u (by linarith [hu.1])]
      simpa only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right] using this
    · rw [hW s hs, hW t ht]
      simpa only [Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right, sub_left_inj] using
        ⟨h1, h2, heq⟩

/-- A closed condition holding at all elements of `F` above `s < sup F` holds at `sup F`. -/
lemma fvo_sSup_le {F : Set ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hne : F.Nonempty)
    (hb : BddAbove F) {s c : ℝ} (hs : s < sSup F) (h : ∀ t ∈ F, s < t → f t ≤ c) :
    f (sSup F) ≤ c := by
  by_contra hc
  push Not at hc
  have hev : ∀ᶠ x in 𝓝 (sSup F), c < f x := hf.continuousAt.eventually (lt_mem_nhds hc)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hne
    (max_lt hs (by linarith : sSup F - ε < sSup F))
  have h1 := le_csSup hb ht
  have h2 := le_max_left s (sSup F - ε)
  have h3 := le_max_right s (sSup F - ε)
  have := hball (show dist t (sSup F) < ε by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  linarith [h t ht (by linarith)]

/-! ### The positive arc -/

/-- Positive arc (first part of the proof of Lemma 23): for every maximal proper cone interval
`[v,i]` of a parent `[a,b] = [vZ σ, σ]`, there is `s ∈ (a, v)` below `Z(v)` in both coordinates. -/
theorem fvo_posArc_det {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) (hS : fvo_StrictCone Z)
    (hL : fvo_LowInf Z) (hR : ∀ q : ℚ, fvo_ExitProp (fun s => Z (q - max s 0) - Z q))
    {σ t : ℝ} (hσ : IsConeTime Z σ) (ht : IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t) :
    ∃ s ∈ Ioo (vZ Z σ) (vZ Z t), (Z s).1 < (Z (vZ Z t)).1 ∧ (Z s).2 < (Z (vZ Z t)).2 := by
  obtain ⟨htc, hsub, hmax⟩ := ht
  have hci := fvo_ci_vZ hZ hS hL htc
  have hσci := fvo_ci_vZ hZ hS hL hσ
  have hav : vZ Z σ < vZ Z t := (hsub ⟨le_rfl, hci.1.le⟩).1
  have htb : t < σ := (hsub ⟨hci.1.le, le_rfl⟩).2
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn htb
  have hW : ∀ x, 0 ≤ x → (fun s => Z (q - max s 0) - Z q) x = Z (q - x) - Z q :=
    fun x hx => by simp only [max_eq_left hx]
  have hmf : fvo_MaxFwd (fun s => Z (q - max s 0) - Z q) (q - t) (q - vZ Z t) := by
    have h0 : 0 ≤ (q : ℝ) - t := by linarith
    refine ⟨h0, (fvo_fwd_iff hW h0).2 (by rw [sub_sub_cancel, sub_sub_cancel]; exact hci), ?_⟩
    rintro ⟨s', t', hs'0, hfw, hs's, htt', hne⟩
    have hci' := (fvo_fwd_iff hW hs'0).1 hfw
    obtain ⟨hct', hv'⟩ := fvo_vZ_eq hS hL hci'
    have hii' : t ≤ q - s' := by linarith
    rcases eq_or_lt_of_le hii' with heq | hlt
    · have h1 : vZ Z t = q - t' := by rw [heq]; exact hv'
      rcases hne with h | h <;> linarith
    · have hZi : (Z (q - s')).1 < (Z t).1 ∧ (Z (q - s')).2 < (Z t).2 :=
        hci'.2.1 t ⟨by linarith [hci.1], hlt⟩
      have hv'v : q - t' < vZ Z t := by
        rcases eq_or_lt_of_le (show (q : ℝ) - t' ≤ vZ Z t by linarith) with h | h
        · exfalso
          obtain ⟨_, _, hv1, hv2, -⟩ := hci
          rcases hci'.2.2.2.2 with h' | h' <;> rw [h] at h' <;> linarith [hZi.1, hZi.2]
        · exact h
      have hav' : vZ Z σ < q - t' := by
        by_contra hle
        push Not at hle
        have hai : vZ Z σ < q - s' := by linarith [hci.1]
        have hin := inCone_Icc_vZ hZ hct' (fvo_bdd hL _) (vZ Z σ) ⟨by rw [hv']; exact hle, hai.le⟩
        have hσi := hσci.2.1 (q - s') ⟨hai, by linarith⟩
        rcases hσci.2.2.2.2 with h | h
        · linarith [hin.1, hσi.1]
        · linarith [hin.2, hσi.2]
      refine hmax ⟨q - s', hct', ?_, ?_⟩
      · rw [hv']
        intro x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [hv']
        intro x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨x, hx, h1, h2⟩ := hR q (q - t) (q - vZ Z t) hmf (vZ Z t - vZ Z σ) (by linarith)
  have hx0 : 0 ≤ x := by linarith [hx.1, hci.1]
  have hv0 : 0 ≤ (q : ℝ) - vZ Z t := by linarith [hci.1]
  rw [hW x hx0, hW _ hv0] at h1 h2
  simp only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right, sub_sub_cancel] at h1 h2
  exact ⟨q - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, h1, h2⟩

/-! ### Existence -/

/-- Step 1 of existence: a hamburger-direction seed interval `[v(i), i]` inside the parent,
with `V` above `V(i)` on `[a, v(i)]`. -/
lemma fvo_seed (hZ : Continuous Z) (hS : fvo_StrictCone Z) (hL : fvo_LowInf Z)
    (hHR : fvo_HitRecords Z) {σ : ℝ} (hσ : IsConeTime Z σ)
    (hUab : (Z (vZ Z σ)).1 = (Z σ).1) (hVab : (Z σ).2 < (Z (vZ Z σ)).2) (h0 : vZ Z σ < 0)
    (h0' : 0 < σ) :
    ∃ i, IsConeTime Z i ∧ vZ Z σ < vZ Z i ∧ i < σ ∧
      ∀ s ∈ Icc (vZ Z σ) (vZ Z i), (Z i).2 < (Z s).2 := by
  have hσci := fvo_ci_vZ hZ hS hL hσ
  have hint := hσci.2.1
  have hV : ∀ s ∈ Ico (vZ Z σ) σ, (Z σ).2 < (Z s).2 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]; exact hVab
    · exact (hint s ⟨h, hs.2⟩).2
  obtain ⟨r, hr0, hrσ⟩ := exists_rat_btwn h0'
  have hr0' : (0 : ℝ) < r := hr0
  have hK : (Icc (vZ Z σ) (r : ℝ)).Nonempty := ⟨vZ Z σ, le_rfl, by linarith⟩
  obtain ⟨s0, hs0, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hK (continuous_snd.comp hZ).continuousOn
  have hs0V : (Z σ).2 < (Z s0).2 := hV s0 ⟨hs0.1, by linarith [hs0.2]⟩
  obtain ⟨L, hL1, hL2⟩ := exists_rat_btwn hs0V
  obtain ⟨N, hN⟩ := exists_nat_gt σ
  have hrN : (r : ℝ) ≤ N := by linarith
  have hrec := hHR .C r L N (by exact_mod_cast hr0) hrN
  have hTdef : fvo_hit .C r L N Z =
      sInf {u : ℝ | u ∈ Icc (r : ℝ) N ∧ ((Z u).2 ≤ L ∨ u = N)} := rfl
  generalize fvo_hit .C r L N Z = T at hrec hTdef
  set S : Set ℝ := {u : ℝ | u ∈ Icc (r : ℝ) N ∧ ((Z u).2 ≤ L ∨ u = N)} with hSdef
  have hScl : IsClosed S :=
    isClosed_Icc.inter ((isClosed_le (continuous_snd.comp hZ) continuous_const).union
      isClosed_singleton)
  have hbS : σ ∈ S := ⟨⟨by linarith, hN.le⟩, Or.inl (by linarith)⟩
  have hSbdd : BddBelow S := ⟨r, fun u hu => hu.1.1⟩
  have hTS : T ∈ S := hTdef ▸ hScl.csInf_mem ⟨σ, hbS⟩ hSbdd
  have hTσ : T ≤ σ := hTdef ▸ csInf_le hSbdd hbS
  have hTV : (Z T).2 ≤ L := hTS.2.resolve_right (fun h => by linarith)
  have hrT : (r : ℝ) < T := by
    rcases eq_or_lt_of_le hTS.1.1 with h | h
    · exfalso
      rw [← h] at hTV
      have : (Z s0).2 ≤ (Z r).2 := isMinOn_iff.mp hmin r ⟨by linarith, le_rfl⟩
      linarith
    · exact h
  have hbelow : ∀ u ∈ Ico (r : ℝ) T, (L : ℝ) < (Z u).2 := by
    intro u hu
    by_contra hle
    push Not at hle
    have : T ≤ u := hTdef ▸ csInf_le hSbdd ⟨⟨hu.1, by linarith [hu.2]⟩, Or.inl hle⟩
    linarith [hu.2]
  have hTlt : T < σ := by
    rcases eq_or_lt_of_le hTσ with h | h
    · exfalso
      have hev : ∀ᶠ x in 𝓝 σ, (Z x).2 < L :=
        (continuous_snd.comp hZ).continuousAt.eventually (gt_mem_nhds hL1)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hu1 : max (r : ℝ) (σ - ε / 2) < σ := max_lt hrσ (by linarith)
      have hu2 := le_max_left (r : ℝ) (σ - ε / 2)
      have hu3 := le_max_right (r : ℝ) (σ - ε / 2)
      have h1 := hbelow _ ⟨hu2, by linarith⟩
      have h2 := hball (show dist (max (r : ℝ) (σ - ε / 2)) σ < ε by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      linarith
    · exact h
  have hVaT : ∀ s ∈ Ico (vZ Z σ) T, (L : ℝ) < (Z s).2 := by
    intro s hs
    rcases le_or_gt s r with h | h
    · have : (Z s0).2 ≤ (Z s).2 := isMinOn_iff.mp hmin s ⟨hs.1, h⟩; linarith
    · exact hbelow s ⟨h.le, hs.2⟩
  have hUT : (Z (vZ Z σ)).1 < (Z T).1 := by
    rw [hUab]; exact (hint T ⟨by linarith, hTlt⟩).1
  have hev : ∀ᶠ x in 𝓝 T, (Z (vZ Z σ)).1 < (Z x).1 :=
    (continuous_fst.comp hZ).continuousAt.eventually (lt_mem_nhds hUT)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨u, hu, hrecs, hlow⟩ := hrec (min δ (σ - T)) (lt_min hδ (by linarith))
  have hm1 := min_le_left δ (σ - T)
  have hm2 := min_le_right δ (σ - T)
  have hiσ : T + u < σ := by linarith [hu.2]
  have hUi : (Z (vZ Z σ)).1 < (Z (T + u)).1 := hball (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have hev2 : ∀ᶠ x in 𝓝 T, (Z (T + u)).1 < (Z x).1 ∧ (Z (T + u)).2 < (Z x).2 :=
    ((continuous_fst.comp hZ).continuousAt.eventually (lt_mem_nhds hlow.1)).and
      ((continuous_snd.comp hZ).continuousAt.eventually (lt_mem_nhds hlow.2))
  obtain ⟨δ2, hδ2, hball2⟩ := Metric.eventually_nhds_iff.mp hev2
  have hmem : T - δ2 / 2 ∈ coneSet Z (T + u) := by
    refine ⟨by linarith [hu.1], fun s hs => ?_⟩
    rcases lt_or_ge s T with h | h
    · have := hball2 (show dist s T < δ2 by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1])
      exact ⟨this.1.le, this.2.le⟩
    · rcases eq_or_lt_of_le hs.2 with h' | h'
      · rw [h']; exact ⟨le_rfl, le_rfl⟩
      · have := hrecs (s - T) ⟨by linarith, by linarith⟩
        have e : T + (s - T) = s := by ring
        rw [e] at this
        exact ⟨this.1.le, this.2.le⟩
  have hic : IsConeTime Z (T + u) := ⟨_, hmem⟩
  have hb := fvo_bdd hL (T + u)
  have hvT : vZ Z (T + u) < T := lt_of_le_of_lt (csInf_le hb hmem) (by linarith)
  have hav : vZ Z σ < vZ Z (T + u) := by
    by_contra hle
    push Not at hle
    have := (inCone_Icc_vZ hZ hic hb (vZ Z σ) ⟨hle, by linarith [hu.1]⟩).1
    linarith
  refine ⟨T + u, hic, hav, hiσ, fun s hs => ?_⟩
  have : (L : ℝ) < (Z s).2 := hVaT s ⟨hs.1, by linarith [hs.2]⟩
  linarith [hlow.2]

/-- Step 2 of existence: from a seed, the supremum of the nested proper cone intervals containing
it is an outward maximal proper cone interval in the hamburger direction. -/
lemma fvo_exists_of_seed (hZ : Continuous Z) (hS : fvo_StrictCone Z) (hL : fvo_LowInf Z)
    {σ τ i : ℝ} (hσ : IsConeTime Z σ) (hUab : (Z (vZ Z σ)).1 = (Z σ).1)
    (h0 : vZ Z σ < 0) (h0' : 0 < σ) (hτ : τ < σ)
    (hnext : ∀ s, RootC Z s → τ < s → σ ≤ s) (hi : IsConeTime Z i)
    (hai : vZ Z σ < vZ Z i) (hib : i < σ)
    (hVi : ∀ s ∈ Icc (vZ Z σ) (vZ Z i), (Z i).2 < (Z s).2) :
    ∃ t, IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t ∧ ¬ IsLeftConeTime Z t ∧
      uZ Z t < vZ Z σ := by
  have hσci := fvo_ci_vZ hZ hS hL hσ
  have hici := fvo_ci_vZ hZ hS hL hi
  have hint := hσci.2.1
  have hvi := hici.1
  set F : Set ℝ := {t | IsConeTime Z t ∧ Icc (vZ Z t) t ⊆ Ioo (vZ Z σ) σ ∧
    Icc (vZ Z i) i ⊆ Icc (vZ Z t) t} with hF
  have hiF : i ∈ F :=
    ⟨hi, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, subset_rfl⟩
  have hFprop : ∀ t ∈ F, vZ Z σ < vZ Z t ∧ vZ Z t ≤ vZ Z i ∧ i ≤ t ∧ t < σ ∧
      (Z t).1 = (Z (vZ Z t)).1 ∧ (Z t).2 < (Z (vZ Z t)).2 := by
    rintro t ⟨htc, hsub, hsub2⟩
    have htci := fvo_ci_vZ hZ hS hL htc
    have h1 := hsub ⟨le_rfl, htci.1.le⟩
    have h2 := hsub ⟨htci.1.le, le_rfl⟩
    have h3 := hsub2 ⟨le_rfl, hvi.le⟩
    have h4 := hsub2 ⟨hvi.le, le_rfl⟩
    have hin := inCone_Icc_vZ hZ htc (fvo_bdd hL t) i h4
    have hV : (Z t).2 < (Z (vZ Z t)).2 := lt_of_le_of_lt hin.2 (hVi _ ⟨h1.1.le, h3.1⟩)
    refine ⟨h1.1, h3.1, h4.2, h2.2, ?_, hV⟩
    rcases htci.2.2.2.2 with h | h
    · exact h.symm
    · exact absurd h (ne_of_gt hV)
  have hFne : F.Nonempty := ⟨i, hiF⟩
  have hFbdd : BddAbove F := ⟨σ, fun t ht => (hFprop t ht).2.2.2.1.le⟩
  have hiw : i ≤ sSup F := le_csSup hFbdd hiF
  have hwσ : sSup F ≤ σ := csSup_le hFne fun t ht => (hFprop t ht).2.2.2.1.le
  have hcone : ∀ s ∈ Icc (vZ Z i) (sSup F), InCone Z (sSup F) s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]; exact ⟨le_rfl, le_rfl⟩
    have key : ∀ t ∈ F, s < t → InCone Z t s := fun t ht hst =>
      inCone_Icc_vZ hZ ht.1 (fvo_bdd hL t) s ⟨((hFprop t ht).2.1).trans hs.1, hst.le⟩
    exact ⟨fvo_sSup_le (continuous_fst.comp hZ) hFne hFbdd h (fun t ht hst => (key t ht hst).1),
      fvo_sSup_le (continuous_snd.comp hZ) hFne hFbdd h (fun t ht hst => (key t ht hst).2)⟩
  have hmemw : vZ Z i ∈ coneSet Z (sSup F) := ⟨by linarith, hcone⟩
  have hwc : IsConeTime Z (sSup F) := ⟨_, hmemw⟩
  have hvw : vZ Z (sSup F) ≤ vZ Z i := csInf_le (fvo_bdd hL _) hmemw
  rcases eq_or_lt_of_le hwσ with hwσ' | hwσ'
  · exfalso
    by_cases hroot : ∃ t ∈ F, max τ 0 < t ∧ vZ Z t < 0
    · obtain ⟨t, htF, hlt, hneg⟩ := hroot
      have := hnext t ⟨htF.1, hneg, lt_of_le_of_lt (le_max_right _ _) hlt⟩
        (lt_of_le_of_lt (le_max_left _ _) hlt)
      linarith [(hFprop t htF).2.2.2.1]
    · push Not at hroot
      obtain ⟨t0, ht0F, ht0⟩ := exists_lt_of_lt_csSup hFne
        (show max τ 0 < sSup F by rw [hwσ']; exact max_lt hτ h0')
      have hK : (Icc 0 (vZ Z i)).Nonempty :=
        ⟨vZ Z t0, hroot t0 ht0F ht0, (hFprop t0 ht0F).2.1⟩
      obtain ⟨s0, hs0, hmin⟩ :=
        isCompact_Icc.exists_isMinOn hK (continuous_fst.comp hZ).continuousOn
      have hs0σ : (Z σ).1 < (Z s0).1 :=
        (hint s0 ⟨by linarith [hs0.1], by linarith [hs0.2]⟩).1
      have hev : ∀ᶠ x in 𝓝 σ, (Z x).1 < (Z s0).1 :=
        (continuous_fst.comp hZ).continuousAt.eventually (gt_mem_nhds hs0σ)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      obtain ⟨t, htF, htlt⟩ := exists_lt_of_lt_csSup hFne
        (show max (max τ 0) (σ - ε) < sSup F by
          rw [hwσ']; exact max_lt (max_lt hτ h0') (by linarith))
      have ht1 := hFprop t htF
      have hm1 := le_max_left (max τ 0) (σ - ε)
      have hm2 := le_max_right (max τ 0) (σ - ε)
      have hvt0 := hroot t htF (by linarith)
      have hU1 : (Z t).1 < (Z s0).1 := hball (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht1.2.2.2.1])
      have hU2 : (Z s0).1 ≤ (Z (vZ Z t)).1 := isMinOn_iff.mp hmin _ ⟨hvt0, ht1.2.1⟩
      linarith [ht1.2.2.2.2.1]
  · have hwint := hint (sSup F) ⟨by linarith, hwσ'⟩
    have hwci := fvo_ci_vZ hZ hS hL hwc
    have haw : vZ Z σ < vZ Z (sSup F) := by
      by_contra hle
      push Not at hle
      have := (inCone_Icc_vZ hZ hwc (fvo_bdd hL _) (vZ Z σ) ⟨hle, by linarith⟩).1
      linarith [hwint.1]
    have hwF : sSup F ∈ F :=
      ⟨hwc, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    obtain ⟨-, -, -, -, -, hVw⟩ := hFprop _ hwF
    refine ⟨sSup F, ⟨hwc, hwF.2.1, ?_⟩, fun h => ?_, ?_⟩
    · rintro ⟨t', ht'c, ht'sub, ht'sup⟩
      have ht'F : t' ∈ F :=
        ⟨ht'c, ht'sub, fun x hx => Ioo_subset_Icc_self (ht'sup (hwF.2.2 hx))⟩
      have h1 := le_csSup hFbdd ht'F
      have h2 := (ht'sup ⟨hwci.1.le, le_rfl⟩).2
      linarith
    · exact absurd h.2 (ne_of_lt hVw)
    · have hwi : (Z (sSup F)).2 ≤ (Z i).2 :=
        (inCone_Icc_vZ hZ hwc (fvo_bdd hL _) i ⟨by linarith, hiw⟩).2
      have hno : ∀ s ∈ Icc (vZ Z σ) (sSup F), (Z (sSup F)).2 ≤ (Z s).2 := by
        intro s hs
        rcases le_or_gt s (vZ Z i) with h | h
        · exact hwi.trans (hVi s ⟨hs.1, h⟩).le
        · exact (inCone_Icc_vZ hZ hwc (fvo_bdd hL _) s ⟨by linarith, hs.2⟩).2
      have hVaw : (Z (sSup F)).2 < (Z (vZ Z σ)).2 :=
        lt_of_le_of_lt hwi (hVi _ ⟨le_rfl, hai.le⟩)
      have hev : ∀ᶠ x in 𝓝 (vZ Z σ), (Z (sSup F)).2 < (Z x).2 :=
        (continuous_snd.comp hZ).continuousAt.eventually (lt_mem_nhds hVaw)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hU : ∀ ts ∈ uSet Z (sSup F), ts ≤ vZ Z σ - δ := by
        rintro ts ⟨htsw, -, s, hs, hsV⟩
        by_contra hgt
        push Not at hgt
        rcases le_or_gt s (vZ Z σ) with h | h
        · have := hball (show dist s (vZ Z σ) < δ by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1])
          linarith
        · linarith [hno s ⟨h.le, hs.2⟩]
      have hne : (uSet Z (sSup F)).Nonempty := by
        obtain ⟨s1, hs1, hU1⟩ := hL.1 (Z (sSup F)).1 (sSup F - 1)
        obtain ⟨s2, hs2, hV2⟩ := hL.2 (Z (sSup F)).2 s1
        exact ⟨s2, by linarith, ⟨s1, ⟨hs2, by linarith⟩, hU1⟩,
          ⟨s2, ⟨le_rfl, by linarith⟩, hV2⟩⟩
      calc uZ Z (sSup F) ≤ vZ Z σ - δ := csSup_le hne hU
        _ < vZ Z σ := by linarith

/-- Existence (second part of the proof of Lemma 23), hamburger direction. -/
theorem fvo_exists_det {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) (hS : fvo_StrictCone Z)
    (hL : fvo_LowInf Z) (hHR : fvo_HitRecords Z) {σ τ : ℝ} (hσ : IsConeTime Z σ)
    (hσd : ¬ IsLeftConeTime Z σ) (h0 : vZ Z σ < 0) (h0' : 0 < σ) (hτ : τ < σ)
    (hnext : ∀ s, RootC Z s → τ < s → σ ≤ s) :
    ∃ t, IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t ∧ ¬ IsLeftConeTime Z t ∧ uZ Z t < vZ Z σ := by
  have hσci := fvo_ci_vZ hZ hS hL hσ
  have hUab : (Z (vZ Z σ)).1 = (Z σ).1 := by
    rcases hσci.2.2.2.2 with h | h
    · exact h
    · exact absurd ⟨hσ, h.symm⟩ hσd
  have hVab : (Z σ).2 < (Z (vZ Z σ)).2 :=
    lt_of_le_of_ne hσci.2.2.2.1 (fun h => hσd ⟨hσ, h⟩)
  obtain ⟨i, hic, hai, hiσ, hVi⟩ := fvo_seed hZ hS hL hHR hσ hUab hVab h0 h0'
  exact fvo_exists_of_seed hZ hS hL hσ hUab h0 h0' hτ hnext hic hai hiσ hVi

/-! ### The cheeseburger direction, by swapping coordinates -/

lemma fvo_isMaximal_swap (I : Set ℝ) (t : ℝ) :
    IsMaximalConeTime (fun s => (Z s).swap) I t ↔ IsMaximalConeTime Z I t := by
  unfold IsMaximalConeTime
  simp only [isConeTime_swap, vZ_swap]

lemma fvo_hit_swap (b : Sheffield.Burger) (r L N : ℝ) :
    fvo_hit b r L N (fun s => (Z s).swap) = fvo_hit b.swap r L N Z := by
  unfold fvo_hit
  cases b <;> rfl

/-- Existence, cheeseburger direction. -/
theorem fvo_exists_det' {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) (hS : fvo_StrictCone Z)
    (hL : fvo_LowInf Z) (hHR : fvo_HitRecords Z) {σ τ : ℝ} (hσ : IsConeTime Z σ)
    (hσd : ¬ IsRightConeTime Z σ) (h0 : vZ Z σ < 0) (h0' : 0 < σ) (hτ : τ < σ)
    (hnext : ∀ s, RootC Z s → τ < s → σ ≤ s) :
    ∃ t, IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t ∧ ¬ IsRightConeTime Z t ∧
      uZ Z t < vZ Z σ := by
  have hZ' : Continuous (fun s => (Z s).swap) := continuous_swap.comp hZ
  have hS' : fvo_StrictCone (fun s => (Z s).swap) := by
    intro t ht s hs
    rw [isConeTime_swap] at ht
    rw [vZ_swap] at hs
    have := hS t ht s hs
    exact ⟨this.2, this.1⟩
  have hL' : fvo_LowInf (fun s => (Z s).swap) := ⟨hL.2, hL.1⟩
  have hHR' : fvo_HitRecords (fun s => (Z s).swap) := by
    intro b r L N hr hrN
    have h := hHR b.swap r L N hr hrN
    rw [fvo_hit_swap]
    intro ε hε
    obtain ⟨u, hu, h1, h2⟩ := h ε hε
    exact ⟨u, hu, fun x hx => ⟨(h1 x hx).2, (h1 x hx).1⟩, h2.2, h2.1⟩
  have hσ' : IsConeTime (fun s => (Z s).swap) σ := (isConeTime_swap σ).2 hσ
  have hσd' : ¬ IsLeftConeTime (fun s => (Z s).swap) σ := by
    rintro ⟨-, h⟩
    rw [vZ_swap] at h
    exact hσd ⟨hσ, h⟩
  have h0s : vZ (fun s => (Z s).swap) σ < 0 := by rw [vZ_swap]; exact h0
  have hnext' : ∀ s, RootC (fun s => (Z s).swap) s → τ < s → σ ≤ s := by
    rintro s ⟨h1, h2, h3⟩
    rw [isConeTime_swap] at h1
    rw [vZ_swap] at h2
    exact hnext s ⟨h1, h2, h3⟩
  obtain ⟨t, htm, hnl, hu⟩ := fvo_exists_det hZ' hS' hL' hHR' hσ' hσd' h0s h0' hτ hnext'
  rw [vZ_swap, fvo_isMaximal_swap] at htm
  rw [uZ_swap, vZ_swap] at hu
  refine ⟨t, htm, fun h => hnl ⟨(isConeTime_swap t).2 h.1, ?_⟩, hu⟩
  rw [vZ_swap]
  exact h.2

end FV
