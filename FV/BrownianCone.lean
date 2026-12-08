import GMSConeTimes.ConeLimit4b

/-!
# FV §2.4: Brownian cone regularity — the pathwise (deterministic) layer

Results `lem:cl-level-avoidance` (7), `cor:bi-cone-strict` (8), `lem:bi-cone-nonreturn` (9) are
statements "almost surely, the path has property X". This file contains the pathwise parts:

* `fva_LevelAvoidOn Z a b`: the conclusion of Lemma 7 on the time window `(a,b)`: no coordinate
  takes the same value at a local minimum `u` and at a strictly later weak cone time `t`
  (the cone interval witnessed inside `(a,b)`). On the whole line: `∀ a b`.
* `fva_cone_strict_of_avoid`: **the proof of Corollary 8** (pathwise: Lemma 7's conclusion implies
  strictness `Bᵢ(u) > Bᵢ(t)` inside every nondegenerate weak cone interval).
* `fva_avoid_of_ABC`: **the deterministic part of the proof of Lemma 7**: Lemma 7's conclusion
  follows from three countable families of path properties:
  (C) no coordinate is constant on a rational interval; (B) immediately after the first hitting time
  `T` of the minimum level `L = min_{[b₀,b₁]} f` after a rational `q`, the coordinate goes below `L`;
  (A) such a `T` is not a weak cone time.
* `fva_NonReturn`: the conclusion of Lemma 9.
* Link to GMS I's Lemma 6.6 (`GMS.uZ_tendsto_left/right`): `fva_coneRegCone_of` derives the
  hypotheses H1, H2, H4 there (H4 only at cone times) from the conclusions of Lemmas 7 and 9.

FINDING (GMS I import `GMS.Imported.ConeRegular`): its H4 conjuncts quantify over **all** `t`, not
only cone times. In that form H4 fails almost surely for Brownian motion: let `s` be the argmin of
`U` on `[0,1]` (a.s. interior, a local minimum) and `t` the first time after `1` at which `U`
returns to `U(s)` (finite a.s. by recurrence). Then `U(s) = U(t)` and `U ≥ U(t)` on `[s,t]`, but
`U ≥ U(s)` just left of `s` (see `fva_H4_fails_at_local_min`). Hence `Imported.ConeRegular` was false as stated. (Fixed upstream in gms-cone-times-lean commit 1e4c067: H4 is now required only at cone times, matching `fva_ConeRegCone`.)
`uZ_tendsto_left/right` only use H4 at the cone time `t`, which is what `fva_ConeRegCone` provides.
-/

open Set Filter Topology GMS

noncomputable section

namespace FV

/-- `t` is a weak backward cone time of `Z` with a cone interval `[t', t]`, `a < t'`. -/
def fva_ConeIn (Z : ℝ → ℝ × ℝ) (a t : ℝ) : Prop :=
  ∃ t', a < t' ∧ t' < t ∧ ∀ s ∈ Icc t' t, InCone Z t s

/-- Conclusion of **Lemma `lem:cl-level-avoidance`** on the window `(a,b)`. -/
def fva_LevelAvoidOn (Z : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  ∀ u t : ℝ, a < u → u < t → t < b → fva_ConeIn Z a t →
    (IsLocalMin (fun r => (Z r).1) u → (Z u).1 ≠ (Z t).1) ∧
    (IsLocalMin (fun r => (Z r).2) u → (Z u).2 ≠ (Z t).2)

/-- Conclusion of **Lemma `lem:bi-cone-nonreturn`** on the window `(a,b)`: no `s < t` in `(a,b)`
with `Z(s) = Z(t)` and `Z ≥ Z(t)` on `[s,t]`. -/
def fva_NonReturnOn (Z : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  ∀ s t : ℝ, a < s → s < t → t < b → Z s = Z t → ¬ ∀ u ∈ Icc s t, InCone Z t u

/-- **Corollary `cor:bi-cone-strict`, pathwise.** If `Z` satisfies the conclusion of Lemma 7 on
`(a,b)`, every nondegenerate weak cone interval `[s,t] ⊂ (a,b)` satisfies `Zᵢ(u) > Zᵢ(t)` for
`s < u < t`, `i = 1,2`. -/
theorem fva_cone_strict_of_avoid {Z : ℝ → ℝ × ℝ} {a b : ℝ} (hZ : fva_LevelAvoidOn Z a b)
    {s t : ℝ} (has : a < s) (hst : s < t) (htb : t < b) (hc : ∀ r ∈ Icc s t, InCone Z t r) :
    ∀ u ∈ Ioo s t, (Z t).1 < (Z u).1 ∧ (Z t).2 < (Z u).2 := by
  intro u hu
  have hcone : fva_ConeIn Z a t := ⟨s, has, hst, hc⟩
  have hnb : Ioo s t ∈ 𝓝 u := Ioo_mem_nhds hu.1 hu.2
  have h := hZ u t (has.trans hu.1) hu.2 htb hcone
  have hin := hc u ⟨hu.1.le, hu.2.le⟩
  refine ⟨lt_of_le_of_ne hin.1 fun heq => h.1 ?_ heq.symm,
    lt_of_le_of_ne hin.2 fun heq => h.2 ?_ heq.symm⟩
  · exact Filter.eventually_of_mem hnb fun y hy =>
      heq.symm.le.trans (hc y ⟨hy.1.le, hy.2.le⟩).1 |>.trans_eq' rfl
  · exact Filter.eventually_of_mem hnb fun y hy =>
      heq.symm.le.trans (hc y ⟨hy.1.le, hy.2.le⟩).2 |>.trans_eq' rfl

/-- `T` is the first time `≥ q` at which `f = L`. -/
def fva_FirstHit (f : ℝ → ℝ) (q L T : ℝ) : Prop :=
  q ≤ T ∧ f T = L ∧ ∀ r, q ≤ r → r < T → f r ≠ L

/-- `L` is the minimum of `f` on `[b₀, b₁]`. -/
def fva_IsMinVal (f : ℝ → ℝ) (b0 b1 L : ℝ) : Prop :=
  (∃ y ∈ Icc b0 b1, f y = L) ∧ ∀ y ∈ Icc b0 b1, L ≤ f y

/-- Core of the proof of Lemma 7 for one coordinate `f`, with an abstract cone predicate `Cn`. -/
lemma fva_avoid_core {f : ℝ → ℝ} (hf : Continuous f) (Cn : ℝ → Prop) {a b : ℝ}
    (hC : ∀ c d : ℚ, a < c → c < d → (d : ℝ) < b →
      ∃ q1 q2 : ℚ, (c : ℝ) < q1 ∧ (q1 : ℝ) < d ∧ (c : ℝ) < q2 ∧ (q2 : ℝ) < d ∧ f q1 ≠ f q2)
    (hB : ∀ b0 b1 q : ℚ, ∀ L T : ℝ, a < b0 → b0 < b1 → b1 < q → fva_IsMinVal f b0 b1 L →
      L < f q → fva_FirstHit f q L T → T < b → ∀ ε > 0, ∃ r ∈ Ioo T (T + ε), f r < L)
    (hA : ∀ b0 b1 q : ℚ, ∀ L T : ℝ, a < b0 → b0 < b1 → b1 < q → fva_IsMinVal f b0 b1 L →
      L < f q → fva_FirstHit f q L T → T < b → ¬ Cn T)
    {u t : ℝ} (hau : a < u) (hut : u < t) (htb : t < b) (hCt : Cn t)
    (hcone : ∃ t', a < t' ∧ t' < t ∧ ∀ s ∈ Icc t' t, f t ≤ f s) (hmin : IsLocalMin f u) :
    f u ≠ f t := by
  intro heq
  obtain ⟨t', hat', ht't, hcn⟩ := hcone
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmin
  obtain ⟨b0, hb0l, hb0r⟩ := exists_rat_btwn (show max a (u - δ) < u from
    max_lt hau (by linarith))
  obtain ⟨b1, hb1l, hb1r⟩ := exists_rat_btwn (show u < min t (u + δ) from
    lt_min hut (by linarith))
  have hab0 : a < b0 := (le_max_left _ _).trans_lt hb0l
  have hb0u : u - δ < b0 := (le_max_right _ _).trans_lt hb0l
  have hb1t : (b1 : ℝ) < t := hb1r.trans_le (min_le_left _ _)
  have hb1u : (b1 : ℝ) < u + δ := hb1r.trans_le (min_le_right _ _)
  have hL : fva_IsMinVal f b0 b1 (f u) := by
    refine ⟨⟨u, ⟨hb0r.le, hb1l.le⟩, rfl⟩, fun y hy => hball ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  -- a rational `q ∈ (max b₁ t', t)` with `f q > f u`
  obtain ⟨c1, hc1l, hc1r⟩ := exists_rat_btwn (show max (b1 : ℝ) t' < t from max_lt hb1t ht't)
  obtain ⟨d1, hd1l, hd1r⟩ := exists_rat_btwn hc1r
  have hcd : c1 < d1 := by exact_mod_cast hd1l
  have hac1 : a < (c1 : ℝ) := by
    have := le_max_left (b1 : ℝ) t'
    linarith
  obtain ⟨q1, q2, h1l, h1r, h2l, h2r, hne⟩ := hC c1 d1 hac1 hcd (hd1r.trans htb)
  have hmax := le_max_left (b1 : ℝ) t'
  have hmax' := le_max_right (b1 : ℝ) t'
  have hge1 : f u ≤ f q1 := heq ▸ hcn q1 ⟨by linarith, by linarith⟩
  have hge2 : f u ≤ f q2 := heq ▸ hcn q2 ⟨by linarith, by linarith⟩
  obtain ⟨q, hql, hqr, hfq⟩ : ∃ q : ℚ, max (b1 : ℝ) t' < q ∧ (q : ℝ) < t ∧ f u < f q := by
    rcases lt_or_eq_of_le hge1 with h | h
    · exact ⟨q1, by linarith, by linarith, h⟩
    · exact ⟨q2, by linarith, by linarith, lt_of_le_of_ne hge2 fun h' => hne (h.symm.trans h')⟩
  have hb1q : b1 < q := by exact_mod_cast hmax.trans_lt hql
  -- the first hitting time of `f u` after `q`
  set S := {r | (q : ℝ) ≤ r ∧ f r = f u}
  have hSne : S.Nonempty := ⟨t, hqr.le, heq.symm⟩
  have hSb : BddBelow S := ⟨q, fun r hr => hr.1⟩
  have hScl : IsClosed S := (isClosed_le continuous_const continuous_id).inter (isClosed_eq hf continuous_const)
  set T := sInf S
  have hTS : T ∈ S := hScl.csInf_mem hSne hSb
  have hTt : T ≤ t := csInf_le hSb ⟨hqr.le, heq.symm⟩
  have hFH : fva_FirstHit f q (f u) T :=
    ⟨hTS.1, hTS.2, fun r hqr' hrT hfr => absurd (csInf_le hSb ⟨hqr', hfr⟩) (not_le.2 hrT)⟩
  have hTb : T < b := hTt.trans_lt htb
  rcases lt_or_eq_of_le hTt with hlt | hTeq
  · obtain ⟨r, hr, hfr⟩ := hB b0 b1 q (f u) T hab0 (by exact_mod_cast hb0r.trans hb1l) hb1q hL
      hfq hFH hTb (t - T) (by linarith)
    have := hcn r ⟨by linarith [hr.1, hTS.1], by linarith [hr.2]⟩
    linarith
  · exact hA b0 b1 q (f u) T hab0 (by exact_mod_cast hb0r.trans hb1l) hb1q hL hfq hFH hTb
      (hTeq ▸ hCt)

/-- The path properties (A), (B), (C) of the proof of Lemma 7 for the coordinate `f` of `Z`,
on the window `(a,b)`. -/
def fva_ABC (Z : ℝ → ℝ × ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ c d : ℚ, a < c → c < d → (d : ℝ) < b →
      ∃ q1 q2 : ℚ, (c : ℝ) < q1 ∧ (q1 : ℝ) < d ∧ (c : ℝ) < q2 ∧ (q2 : ℝ) < d ∧ f q1 ≠ f q2) ∧
  (∀ b0 b1 q : ℚ, ∀ L T : ℝ, a < b0 → b0 < b1 → b1 < q → fva_IsMinVal f b0 b1 L →
      L < f q → fva_FirstHit f q L T → T < b → ∀ ε > 0, ∃ r ∈ Ioo T (T + ε), f r < L) ∧
  (∀ b0 b1 q : ℚ, ∀ L T : ℝ, a < b0 → b0 < b1 → b1 < q → fva_IsMinVal f b0 b1 L →
      L < f q → fva_FirstHit f q L T → T < b → ¬ fva_ConeIn Z a T)

/-- **Deterministic part of the proof of Lemma `lem:cl-level-avoidance`.** For a continuous path,
the properties (A), (B), (C) for both coordinates on `(a,b)` imply the conclusion of Lemma 7 on
`(a,b)`. -/
theorem fva_avoid_of_ABC {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) {a b : ℝ}
    (h1 : fva_ABC Z (fun r => (Z r).1) a b) (h2 : fva_ABC Z (fun r => (Z r).2) a b) :
    fva_LevelAvoidOn Z a b := by
  intro u t hau hut htb hCt
  obtain ⟨t', hat', ht't, hcn⟩ := hCt
  exact ⟨fun hm => fva_avoid_core (continuous_fst.comp hZ) (fva_ConeIn Z a) h1.1 h1.2.1 h1.2.2
      hau hut htb ⟨t', hat', ht't, hcn⟩ ⟨t', hat', ht't, fun s hs => (hcn s hs).1⟩ hm,
    fun hm => fva_avoid_core (continuous_snd.comp hZ) (fva_ConeIn Z a) h2.1 h2.2.1 h2.2.2
      hau hut htb ⟨t', hat', ht't, hcn⟩ ⟨t', hat', ht't, fun s hs => (hcn s hs).2⟩ hm⟩

/-! ### Link with GMS I, Lemma 6.6 (`prop-cone-conv`) -/

/-- Version of GMS I's `ConeReg` with H4 required only at cone times `t` (all that
`GMS.uZ_tendsto_left/right` use). -/
def fva_ConeRegCone (Z : ℝ → ℝ × ℝ) : Prop :=
  (∀ s, IsConeTime Z s → ∀ r ∈ Ioo (vZ Z s) s, (Z s).1 < (Z r).1 ∧ (Z s).2 < (Z r).2) ∧
  (∀ s, IsConeTime Z s → Z (vZ Z s) ≠ Z s) ∧
  (∀ M c : ℝ, ∃ s ≤ c, (Z s).1 < M) ∧ (∀ M c : ℝ, ∃ s ≤ c, (Z s).2 < M) ∧
  (∀ t, IsConeTime Z t → ∀ s < t, (Z s).1 = (Z t).1 → (∀ r ∈ Icc s t, (Z t).1 ≤ (Z r).1) →
    ∀ ε > 0, ∃ r ∈ Ioo (s - ε) s, (Z r).1 < (Z t).1) ∧
  (∀ t, IsConeTime Z t → ∀ s < t, (Z s).2 = (Z t).2 → (∀ r ∈ Icc s t, (Z t).2 ≤ (Z r).2) →
    ∀ ε > 0, ∃ r ∈ Ioo (s - ε) s, (Z r).2 < (Z t).2)

lemma fva_bddBelow_coneSet {Z : ℝ → ℝ × ℝ} (h3 : ∀ M c : ℝ, ∃ s ≤ c, (Z s).1 < M) (t : ℝ) :
    BddBelow (coneSet Z t) := by
  obtain ⟨s0, hs0, hs0U⟩ := h3 (Z t).1 t
  refine ⟨s0, fun t' ht' => ?_⟩
  by_contra hlt
  push Not at hlt
  have := (ht'.2 s0 ⟨hlt.le, hs0⟩).1
  linarith

lemma fva_isConeTime_iff {Z : ℝ → ℝ × ℝ} {t : ℝ} :
    IsConeTime Z t ↔ ∀ a, a < t → fva_ConeIn Z a t ∨ ∃ t' ≤ a, t' ∈ coneSet Z t := by
  constructor
  · rintro ⟨t', ht'⟩ a _
    rcases lt_or_ge a t' with h | h
    · exact Or.inl ⟨t', h, ht'.1, ht'.2⟩
    · exact Or.inr ⟨t', h, ht'⟩
  · intro h
    rcases h (t - 1) (by linarith) with ⟨t', -, h1, h2⟩ | ⟨t', -, h'⟩
    · exact ⟨t', h1, h2⟩
    · exact ⟨t', h'⟩

/-- A cone time witnessed by `t'` is witnessed by any `t'' ∈ [t', t)`. -/
lemma fva_coneIn_of_isConeTime {Z : ℝ → ℝ × ℝ} {t : ℝ} (ht : IsConeTime Z t) {a : ℝ}
    (hat : a < t) : fva_ConeIn Z a t := by
  obtain ⟨t', ht't, hc⟩ := ht
  refine ⟨max t' ((a + t) / 2), lt_max_of_lt_right (by linarith),
    max_lt ht't (by linarith), fun s hs => hc s ⟨(le_max_left _ _).trans hs.1, hs.2⟩⟩

/-- **Lemmas 7, 9 ⇒ hypotheses of GMS I Lemma 6.6.** If `Z` is continuous, satisfies the
conclusions of Lemmas 7 and 9 on every window, and `liminf_{t → −∞}` of both coordinates is `−∞`,
then `Z` satisfies `fva_ConeRegCone` (H1, H2, H3, H4 at cone times). -/
theorem fva_coneRegCone_of {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z)
    (h7 : ∀ a b, fva_LevelAvoidOn Z a b) (h9 : ∀ a b, fva_NonReturnOn Z a b)
    (h3 : ∀ M c : ℝ, ∃ s ≤ c, (Z s).1 < M) (h3' : ∀ M c : ℝ, ∃ s ≤ c, (Z s).2 < M) :
    fva_ConeRegCone Z := by
  have hb := fva_bddBelow_coneSet h3
  refine ⟨?_, ?_, h3, h3', ?_, ?_⟩
  · intro s hs r hr
    have hv := vZ_lt hs (hb s)
    exact fva_cone_strict_of_avoid (h7 (vZ Z s - 1) (s + 1)) (by linarith) hv (by linarith)
      (inCone_Icc_vZ hZ hs (hb s)) r hr
  · intro s hs heq
    have hv := vZ_lt hs (hb s)
    exact h9 (vZ Z s - 1) (s + 1) (vZ Z s) s (by linarith) hv (by linarith) heq
      (inCone_Icc_vZ hZ hs (hb s))
  · intro t ht s hst heq hge ε hε
    by_contra hno
    push Not at hno
    have hmin : IsLocalMin (fun r => (Z r).1) s := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (show s - ε < s by linarith) hst) fun y hy => ?_
      rcases lt_or_ge y s with h | h
      · show (Z s).1 ≤ (Z y).1
        rw [heq]; exact hno y ⟨hy.1, h⟩
      · show (Z s).1 ≤ (Z y).1
        rw [heq]; exact hge y ⟨h, hy.2.le⟩
    exact (h7 (s - 1) (t + 1) s t (by linarith) hst (by linarith)
      (fva_coneIn_of_isConeTime ht (by linarith))).1 hmin heq
  · intro t ht s hst heq hge ε hε
    by_contra hno
    push Not at hno
    have hmin : IsLocalMin (fun r => (Z r).2) s := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (show s - ε < s by linarith) hst) fun y hy => ?_
      rcases lt_or_ge y s with h | h
      · show (Z s).2 ≤ (Z y).2
        rw [heq]; exact hno y ⟨hy.1, h⟩
      · show (Z s).2 ≤ (Z y).2
        rw [heq]; exact hge y ⟨h, hy.2.le⟩
    exact (h7 (s - 1) (t + 1) s t (by linarith) hst (by linarith)
      (fva_coneIn_of_isConeTime ht (by linarith))).2 hmin heq

/-- **GMS I Lemma 6.6, `u_Z` assertion for left cone times, under `fva_ConeRegCone`.** -/
theorem fva_uZ_tendsto_left {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) (hR : fva_ConeRegCone Z)
    {Zn : ℕ → ℝ → ℝ × ℝ} (hZn : ∀ n, Continuous (Zn n))
    (hconv : TendstoLocallyUniformly Zn Z atTop) {tn : ℕ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hcone : ∀ n, IsConeTime (Zn n) (tn n))
    (hgap : ∀ᶠ n in atTop, δ < tn n - vZ (Zn n) (tn n)) (ht : Tendsto tn atTop (𝓝 t))
    (hleft : IsLeftConeTime Z t) :
    Tendsto (fun n => uZ (Zn n) (tn n)) atTop (𝓝 (uZ Z t)) :=
  uZ_tendsto_left hZ hZn hconv hδ hcone hgap ht hR.1 hR.2.1 hR.2.2.1
    (hR.2.2.2.2.1 t hleft.1) hleft

/-- **GMS I Lemma 6.6, `u_Z` assertion for right cone times, under `fva_ConeRegCone`.** -/
theorem fva_uZ_tendsto_right {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) (hR : fva_ConeRegCone Z)
    {Zn : ℕ → ℝ → ℝ × ℝ} (hZn : ∀ n, Continuous (Zn n))
    (hconv : TendstoLocallyUniformly Zn Z atTop) {tn : ℕ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hcone : ∀ n, IsConeTime (Zn n) (tn n))
    (hgap : ∀ᶠ n in atTop, δ < tn n - vZ (Zn n) (tn n)) (ht : Tendsto tn atTop (𝓝 t))
    (hright : IsRightConeTime Z t) :
    Tendsto (fun n => uZ (Zn n) (tn n)) atTop (𝓝 (uZ Z t)) :=
  uZ_tendsto_right hZ hZn hconv hδ hcone hgap ht hR.1 hR.2.1 hR.2.2.2.1
    (hR.2.2.2.2.2 t hright.1) hright

/-- The H4 conjunct of GMS I's `ConeReg` (quantified over all `t`) fails as soon as a coordinate
has a local minimum `s` whose level is attained again at a later `t` with `U ≥ U(t)` on `[s,t]`
(which happens almost surely for Brownian motion, e.g. at the first return after a local
minimum). Hence the original `GMS.Imported.ConeRegular` (H4 over all `t`) was false; upstream commit 1e4c067 restricts H4 to cone times. -/
theorem fva_H4_fails_at_local_min {Z : ℝ → ℝ × ℝ} {s t : ℝ} (hst : s < t)
    (hmin : IsLocalMin (fun r => (Z r).1) s) (heq : (Z s).1 = (Z t).1)
    (hge : ∀ r ∈ Icc s t, (Z t).1 ≤ (Z r).1) :
    ¬ (∀ t, ∀ s < t, (Z s).1 = (Z t).1 → (∀ r ∈ Icc s t, (Z t).1 ≤ (Z r).1) →
      ∀ ε > 0, ∃ r ∈ Ioo (s - ε) s, (Z r).1 < (Z t).1) := by
  intro h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmin
  obtain ⟨r, hr, hlt⟩ := h t s hst heq hge δ hδ
  have := hball (show dist r s < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  simp only at this
  linarith

end FV
