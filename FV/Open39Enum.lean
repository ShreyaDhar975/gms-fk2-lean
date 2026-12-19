import FV.Open39Defs

/-!
# FV Lemma 39: the enumeration of the run starts

Source: `source/finite_volume_proof_reviewed.tex`, l.4053-4073.

Deterministic. For a good realization `Z` (`GMS.LP.Good`, only the path fields `cont`, `reg`,
`rat`, `dv`, `runs` are used) having root cone times of both directions at arbitrarily small and
large scales (`fvs_RootTypes`), the run starts admit a strictly increasing enumeration
`σ : ℤ → ℝ` (`GMS.LP.StartEnum`) whose envelopes `[v_Z(σⱼ), σⱼ]` shrink to `0`
(`fvs_Shrink`).

Route.
* `fvs_no_opp`: root cone times of opposite directions cannot accumulate at a point `s > 0`
  with their `v_Z` converging to a common limit `w < s` (in the limit `Z(s) = Z(w)`, and `s` is a
  cone time with `v_Z(s) ≤ w`, contradicting `ConeReg`).
* `fvs_right_const`, `fvs_left_const`: near `s > 0`, root cone times on each side of `s` have a
  single direction (the `v_Z` limits come from the nesting `root_nested`).
* `fvs_loc_fin`, `fvs_fin_Icc`: hence starts are locally finite in `(0, ∞)`.
* `fvs_large_start`, `fvs_small_start`: by `Good.runs`, starts at small and large scales.
* `fvs_enum`: an order isomorphism with `ℤ` (Mathlib's `orderIsoIntOfLinearSuccPredArch`).
* `fvs_shrink_aux`: otherwise `0` would be a cone time, contradicting `Good.rat`.
-/

open Set Filter Topology

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.LP GMS.PS GMS.XA Sheffield

/-! ### Enumerating a discrete set by `ℤ` -/

/-- A set of reals that is locally finite to the right of each of its points, with no largest
and no smallest element, is the range of a strictly increasing map `ℤ → ℝ`. -/
lemma fvs_enum (S : Set ℝ) (hfin : ∀ a b, a ∈ S → (S ∩ Icc a b).Finite) (hne : S.Nonempty)
    (hup : ∀ a ∈ S, ∃ b ∈ S, a < b) (hdown : ∀ a ∈ S, ∃ b ∈ S, b < a) :
    ∃ σ : ℤ → ℝ, StrictMono σ ∧ (∀ j, σ j ∈ S) ∧ ∀ s ∈ S, ∃ j, σ j = s := by
  let : LocallyFiniteOrder S := LocallyFiniteOrder.ofFiniteIcc (fun a b => by
    have h := hfin a b a.2
    refine (h.preimage Subtype.val_injective.injOn).subset ?_
    intro x hx
    exact ⟨x.2, hx.1, hx.2⟩)
  let := LinearLocallyFiniteOrder.succOrder S
  let := LinearLocallyFiniteOrder.predOrder S
  have : NoMaxOrder S := ⟨fun a => by
    obtain ⟨b, hb, hab⟩ := hup a a.2
    exact ⟨⟨b, hb⟩, hab⟩⟩
  have : NoMinOrder S := ⟨fun a => by
    obtain ⟨b, hb, hab⟩ := hdown a a.2
    exact ⟨⟨b, hb⟩, hab⟩⟩
  have : Nonempty S := hne.to_subtype
  let e : S ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  refine ⟨fun j => (e.symm j : ℝ), fun i j hij => e.symm.strictMono hij,
    fun j => (e.symm j).2, fun s hs => ⟨e ⟨s, hs⟩, by simp⟩⟩

/-! ### Squeezing -/

lemma fvs_sq {s : ℝ} {p : ℕ → ℝ} (h1 : ∀ n : ℕ, s - 1 / ((n : ℝ) + 1) ≤ p n)
    (h2 : ∀ n : ℕ, p n ≤ s + 1 / ((n : ℝ) + 1)) : Tendsto p atTop (𝓝 s) := by
  have a := (tendsto_const_nhds (x := s)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have b := (tendsto_const_nhds (x := s)).add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at a
  rw [add_zero] at b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le a b h1 h2

variable {Z : ℝ → ℝ × ℝ}

/-! ### Limits of cone times -/

lemma fvs_inCone_lim (hZ : Continuous Z) {p : ℕ → ℝ} {s w : ℝ}
    (hp : ∀ n, IsConeTime Z (p n)) (hps : Tendsto p atTop (𝓝 s))
    (hpv : Tendsto (fun n => vZ Z (p n)) atTop (𝓝 w)) {r : ℝ} (hr : r ∈ Ioo w s) :
    InCone Z s r := by
  have hev : ∀ᶠ n in atTop, InCone Z (p n) r := by
    filter_upwards [hpv.eventually (gt_mem_nhds hr.1), hps.eventually (lt_mem_nhds hr.2)]
      with n h1 h2
    exact inCone_of_vZ_lt (hp n) h1 r ⟨le_rfl, h2.le⟩
  have hZp : Tendsto (fun n => Z (p n)) atTop (𝓝 (Z s)) := (hZ.tendsto s).comp hps
  exact ⟨le_of_tendsto ((continuous_fst.tendsto _).comp hZp) (hev.mono fun n hn => hn.1),
    le_of_tendsto ((continuous_snd.tendsto _).comp hZp) (hev.mono fun n hn => hn.2)⟩

lemma fvs_cone_lim (hZ : Continuous Z) (hreg : ConeReg Z) {p : ℕ → ℝ} {s w : ℝ}
    (hp : ∀ n, IsConeTime Z (p n)) (hps : Tendsto p atTop (𝓝 s))
    (hpv : Tendsto (fun n => vZ Z (p n)) atTop (𝓝 w)) (hws : w < s) :
    IsConeTime Z s ∧ vZ Z s ≤ w := by
  have hmem : ∀ t' ∈ Ioo w s, t' ∈ coneSet Z s := fun t' ht' => ⟨ht'.2, fun r hr => by
    rcases eq_or_lt_of_le hr.2 with e | e
    · rw [e]; exact ⟨le_rfl, le_rfl⟩
    · exact fvs_inCone_lim hZ hp hps hpv ⟨ht'.1.trans_le hr.1, e⟩⟩
  obtain ⟨m, hm⟩ := exists_between hws
  have hc : IsConeTime Z s := ⟨m, hmem m hm⟩
  refine ⟨hc, le_of_forall_gt_imp_ge_of_dense fun a ha => ?_⟩
  rcases lt_or_ge a s with has | has
  · exact csInf_le (bdd_coneSet hreg s) (hmem a ⟨ha, has⟩)
  · exact (vZ_lt' hreg hc).le.trans has

/-- Left and non-left cone times cannot converge to `s` with `v_Z` converging to a common
`w < s`. -/
lemma fvs_no_opp (hZ : Continuous Z) (hreg : ConeReg Z) {p q : ℕ → ℝ} {s w : ℝ}
    (hp : ∀ n, IsLeftConeTime Z (p n))
    (hq : ∀ n, IsConeTime Z (q n) ∧ ¬ IsLeftConeTime Z (q n))
    (hps : Tendsto p atTop (𝓝 s)) (hqs : Tendsto q atTop (𝓝 s))
    (hpv : Tendsto (fun n => vZ Z (p n)) atTop (𝓝 w))
    (hqv : Tendsto (fun n => vZ Z (q n)) atTop (𝓝 w)) (hws : w < s) : False := by
  obtain ⟨hs, hvs⟩ := fvs_cone_lim hZ hreg (fun n => (hp n).1) hps hpv hws
  have h2 : (Z s).2 = (Z w).2 := by
    have a := (continuous_snd.tendsto _).comp ((hZ.tendsto s).comp hps)
    have b := (continuous_snd.tendsto _).comp ((hZ.tendsto w).comp hpv)
    exact tendsto_nhds_unique a (b.congr fun n => ((hp n).2).symm)
  have h1 : (Z s).1 = (Z w).1 := by
    have a := (continuous_fst.tendsto _).comp ((hZ.tendsto s).comp hqs)
    have b := (continuous_fst.tendsto _).comp ((hZ.tendsto w).comp hqv)
    exact tendsto_nhds_unique a (b.congr fun n =>
      ((right_iff_not_left hZ hreg (hq n).1).2 (hq n).2).2.symm)
  rcases eq_or_lt_of_le hvs with e | e
  · exact hreg.2.1 s hs (by rw [e]; exact Prod.ext h1.symm h2.symm)
  · have := hreg.1 s hs w ⟨e, hws⟩
    linarith [this.1]

/-! ### Limits of `v_Z` along root cone times -/

lemma fvs_vlim_right (hZ : Continuous Z) (hreg : ConeReg Z) (hdv : DistinctV Z) {s : ℝ}
    {t : ℕ → ℝ} (ht : ∀ n, RootC Z (t n)) (hts : ∀ n, s < t n) (hlim : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun n => vZ Z (t n)) atTop (𝓝 (sSup (vZ Z '' {x | RootC Z x ∧ s < x}))) := by
  set A := vZ Z '' {x | RootC Z x ∧ s < x}
  have hbdd : BddAbove A := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hx.1.2.1.le⟩
  have hle : ∀ n, vZ Z (t n) ≤ sSup A := fun n => le_csSup hbdd ⟨t n, ⟨ht n, hts n⟩, rfl⟩
  have hne : A.Nonempty := ⟨_, t 0, ⟨ht 0, hts 0⟩, rfl⟩
  refine tendsto_order.2 ⟨fun a ha => ?_,
    fun a ha => Eventually.of_forall fun n => (hle n).trans_lt ha⟩
  obtain ⟨_, ⟨x, ⟨hx, hsx⟩, rfl⟩, hax⟩ := exists_lt_of_lt_csSup hne ha
  filter_upwards [hlim.eventually (gt_mem_nhds hsx)] with n hn
  exact hax.trans (root_nested hZ hreg hdv (ht n) hx hn)

lemma fvs_vlim_left (hZ : Continuous Z) (hreg : ConeReg Z) (hdv : DistinctV Z) {s T : ℝ}
    (hT : RootC Z T) (hsT : s < T) {t : ℕ → ℝ} (ht : ∀ n, RootC Z (t n)) (hts : ∀ n, t n < s)
    (hlim : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun n => vZ Z (t n)) atTop (𝓝 (sInf (vZ Z '' {x | RootC Z x ∧ x < s}))) := by
  set A := vZ Z '' {x | RootC Z x ∧ x < s}
  have hbdd : BddBelow A := ⟨vZ Z T, by
    rintro _ ⟨x, ⟨hx, hxs⟩, rfl⟩
    exact (root_nested hZ hreg hdv hx hT (hxs.trans hsT)).le⟩
  have hge : ∀ n, sInf A ≤ vZ Z (t n) := fun n => csInf_le hbdd ⟨t n, ⟨ht n, hts n⟩, rfl⟩
  have hne : A.Nonempty := ⟨_, t 0, ⟨ht 0, hts 0⟩, rfl⟩
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hge n),
    fun a ha => ?_⟩
  obtain ⟨_, ⟨x, ⟨hx, hxs⟩, rfl⟩, hxa⟩ := exists_lt_of_csInf_lt hne ha
  filter_upwards [hlim.eventually (lt_mem_nhds hxs)] with n hn
  exact (root_nested hZ hreg hdv hx (ht n) hn).trans hxa

/-- No pair of root cone times of opposite directions in `(a, b)`. -/
def fvs_OneDir (Z : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  ¬ ∃ p q, RootC Z p ∧ RootC Z q ∧ p ∈ Ioo a b ∧ q ∈ Ioo a b ∧
    IsLeftConeTime Z p ∧ ¬ IsLeftConeTime Z q

lemma fvs_right_const (hZ : Continuous Z) (hreg : ConeReg Z) (hdv : DistinctV Z) {s : ℝ}
    (hs : 0 < s) : ∃ δ > 0, fvs_OneDir Z s (s + δ) := by
  by_contra h
  have h' : ∀ n : ℕ, ∃ pq : ℝ × ℝ, RootC Z pq.1 ∧ RootC Z pq.2 ∧
      pq.1 ∈ Ioo s (s + 1 / ((n : ℝ) + 1)) ∧ pq.2 ∈ Ioo s (s + 1 / ((n : ℝ) + 1)) ∧
      IsLeftConeTime Z pq.1 ∧ ¬ IsLeftConeTime Z pq.2 := by
    intro n
    by_contra hn
    exact h ⟨1 / ((n : ℝ) + 1), by positivity, fun ⟨p, q, hpq⟩ => hn ⟨(p, q), hpq⟩⟩
  choose pq hp hq hpI hqI hpl hql using h'
  have hn1 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hps : Tendsto (fun n => (pq n).1) atTop (𝓝 s) :=
    fvs_sq (fun n => by linarith [(hpI n).1, hn1 n]) (fun n => (hpI n).2.le)
  have hqs : Tendsto (fun n => (pq n).2) atTop (𝓝 s) :=
    fvs_sq (fun n => by linarith [(hqI n).1, hn1 n]) (fun n => (hqI n).2.le)
  have hpv := fvs_vlim_right hZ hreg hdv hp (fun n => (hpI n).1) hps
  have hqv := fvs_vlim_right hZ hreg hdv hq (fun n => (hqI n).1) hqs
  have hw : sSup (vZ Z '' {x | RootC Z x ∧ s < x}) ≤ 0 :=
    csSup_le ⟨_, pq 0 |>.1, ⟨hp 0, (hpI 0).1⟩, rfl⟩ (by
      rintro _ ⟨x, hx, rfl⟩; exact hx.1.2.1.le)
  exact fvs_no_opp hZ hreg hpl (fun n => ⟨(hq n).1, hql n⟩) hps hqs hpv hqv (by linarith)

lemma fvs_left_const (hZ : Continuous Z) (hreg : ConeReg Z) (hdv : DistinctV Z) {s T : ℝ}
    (hs : 0 < s) (hT : RootC Z T) (hsT : s < T) : ∃ δ > 0, fvs_OneDir Z (s - δ) s := by
  by_contra h
  have h' : ∀ n : ℕ, ∃ pq : ℝ × ℝ, RootC Z pq.1 ∧ RootC Z pq.2 ∧
      pq.1 ∈ Ioo (s - 1 / ((n : ℝ) + 1)) s ∧ pq.2 ∈ Ioo (s - 1 / ((n : ℝ) + 1)) s ∧
      IsLeftConeTime Z pq.1 ∧ ¬ IsLeftConeTime Z pq.2 := by
    intro n
    by_contra hn
    exact h ⟨1 / ((n : ℝ) + 1), by positivity, fun ⟨p, q, hpq⟩ => hn ⟨(p, q), hpq⟩⟩
  choose pq hp hq hpI hqI hpl hql using h'
  have hn1 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hps : Tendsto (fun n => (pq n).1) atTop (𝓝 s) :=
    fvs_sq (fun n => (hpI n).1.le) (fun n => by linarith [(hpI n).2, hn1 n])
  have hqs : Tendsto (fun n => (pq n).2) atTop (𝓝 s) :=
    fvs_sq (fun n => (hqI n).1.le) (fun n => by linarith [(hqI n).2, hn1 n])
  have hpv := fvs_vlim_left hZ hreg hdv hT hsT hp (fun n => (hpI n).2) hps
  have hqv := fvs_vlim_left hZ hreg hdv hT hsT hq (fun n => (hqI n).2) hqs
  have hbdd : BddBelow (vZ Z '' {x | RootC Z x ∧ x < s}) := ⟨vZ Z T, by
    rintro _ ⟨x, ⟨hx, hxs⟩, rfl⟩
    exact (root_nested hZ hreg hdv hx hT (hxs.trans hsT)).le⟩
  have hw : sInf (vZ Z '' {x | RootC Z x ∧ x < s}) ≤ vZ Z (pq 0).1 :=
    csInf_le hbdd ⟨_, ⟨hp 0, (hpI 0).2⟩, rfl⟩
  exact fvs_no_opp hZ hreg hpl (fun n => ⟨(hq n).1, hql n⟩) hps hqs hpv hqv
    (by linarith [(hp 0).2.1])

/-! ### Local finiteness of the starts -/

lemma fvs_starts_sub {a b : ℝ} (h : fvs_OneDir Z a b) :
    ({σ | IsStart Z σ} ∩ Ioo a b).Subsingleton := by
  have key : ∀ σ₁ σ₂, IsStart Z σ₁ → IsStart Z σ₂ → σ₁ ∈ Ioo a b → σ₂ ∈ Ioo a b →
      ¬ σ₁ < σ₂ := by
    intro σ₁ σ₂ h1 h2 m1 m2 hlt
    obtain ⟨⟨hτR, hτσ, hpred⟩, hdir⟩ := h2.pred
    have hle : σ₁ ≤ predC Z σ₂ := by
      by_contra hc
      push Not at hc
      exact absurd (hpred σ₁ h1.1 hc) (not_le.2 hlt)
    have mτ : predC Z σ₂ ∈ Ioo a b := ⟨m1.1.trans_le hle, hτσ.trans m2.2⟩
    by_cases hl : IsLeftConeTime Z σ₂
    · exact h ⟨σ₂, predC Z σ₂, h2.1, hτR, m2, mτ, hl, fun hτ => (hdir.1 hτ) hl⟩
    · exact h ⟨predC Z σ₂, σ₂, hτR, h2.1, mτ, m2, hdir.2 hl, hl⟩
  intro x hx y hy
  rcases lt_trichotomy x y with e | e | e
  · exact (key x y hx.1 hy.1 hx.2 hy.2 e).elim
  · exact e
  · exact (key y x hy.1 hx.1 hy.2 hx.2 e).elim

lemma fvs_loc_fin (hZ : Continuous Z) (hreg : ConeReg Z) (hdv : DistinctV Z) {s T : ℝ}
    (hs : 0 < s) (hT : RootC Z T) (hsT : s < T) :
    ∃ δ > 0, ({σ | IsStart Z σ} ∩ Ioo (s - δ) (s + δ)).Finite := by
  obtain ⟨δ1, hδ1, h1⟩ := fvs_right_const hZ hreg hdv hs
  obtain ⟨δ2, hδ2, h2⟩ := fvs_left_const hZ hreg hdv hs hT hsT
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  have f1 := (fvs_starts_sub h1).finite
  have f2 := (fvs_starts_sub h2).finite
  refine ((f1.union f2).union (finite_singleton s)).subset ?_
  rintro x ⟨hx, hx1, hx2⟩
  have m1 := min_le_left δ1 δ2
  have m2 := min_le_right δ1 δ2
  rcases lt_trichotomy x s with e | e | e
  · exact Or.inl (Or.inr ⟨hx, by linarith, e⟩)
  · exact Or.inr e
  · exact Or.inl (Or.inl ⟨hx, e, by linarith⟩)

lemma fvs_fin_Icc (hZ : Continuous Z) (hreg : ConeReg Z) (hdv : DistinctV Z)
    (hup : ∀ M, ∃ T, RootC Z T ∧ M < T) {c C : ℝ} (hc : 0 < c) :
    ({σ | IsStart Z σ} ∩ Icc c C).Finite := by
  have hloc : ∀ x ∈ Icc c C, ∃ δ > 0, ({σ | IsStart Z σ} ∩ Ioo (x - δ) (x + δ)).Finite := by
    intro x hx
    obtain ⟨T, hT, hxT⟩ := hup x
    exact fvs_loc_fin hZ hreg hdv (hc.trans_le hx.1) hT hxT
  choose! δ hδ hfin using hloc
  obtain ⟨t, ht, hcov⟩ := isCompact_Icc.elim_nhds_subcover (fun x => Ioo (x - δ x) (x + δ x))
    (fun x hx => Ioo_mem_nhds (by linarith [hδ x hx]) (by linarith [hδ x hx]))
  refine ((t.finite_toSet.biUnion fun x hx => hfin x (ht x hx))).subset ?_
  rintro y ⟨hy, hyI⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hyI)
  exact mem_iUnion₂.2 ⟨x, hx, hy, hyx⟩

/-! ### Starts at small and large scales -/

variable {Xs : ℕ → Seq}

lemma fvs_start_between (G : LP.Good Z Xs) {a b : ℝ}
    (hl : ∃ t, RootC Z t ∧ IsLeftConeTime Z t ∧ t ∈ Ioo a b)
    (hr : ∃ t, RootC Z t ∧ ¬ IsLeftConeTime Z t ∧ t ∈ Ioo a b) :
    ∃ σ, IsStart Z σ ∧ σ ∈ Ioo a b := by
  obtain ⟨t₁, h₁, l₁, m₁⟩ := hl
  obtain ⟨t₂, h₂, l₂, m₂⟩ := hr
  rcases lt_or_gt_of_ne (show t₁ ≠ t₂ from fun e => l₂ (e ▸ l₁)) with e | e
  · obtain ⟨σ, hσ, h1, h2⟩ := G.runs t₁ t₂ h₁ h₂ e ⟨fun _ => l₂, fun _ => l₁⟩
    exact ⟨σ, hσ, m₁.1.trans h1, h2.trans_lt m₂.2⟩
  · obtain ⟨σ, hσ, h1, h2⟩ := G.runs t₂ t₁ h₂ h₁ e
      ⟨fun h => absurd h l₂, fun h => absurd l₁ h⟩
    exact ⟨σ, hσ, m₂.1.trans h1, h2.trans_lt m₁.2⟩

lemma fvs_large_start (G : LP.Good Z Xs) (hR : fvs_RootTypes Z) (M : ℝ) :
    ∃ σ, IsStart Z σ ∧ M < σ := by
  obtain ⟨-, -, ⟨t₁, h₁, l₁, m₁⟩, ⟨t₂, h₂, l₂, m₂⟩⟩ := hR 1 one_pos M
  obtain ⟨σ, hσ, hm⟩ := fvs_start_between G (a := M) (b := max t₁ t₂ + 1)
    ⟨t₁, h₁, l₁, m₁, by linarith [le_max_left t₁ t₂]⟩
    ⟨t₂, h₂, l₂, m₂, by linarith [le_max_right t₁ t₂]⟩
  exact ⟨σ, hσ, hm.1⟩

lemma fvs_small_start (G : LP.Good Z Xs) (hR : fvs_RootTypes Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ, IsStart Z σ ∧ σ ∈ Ioo 0 ε := by
  obtain ⟨⟨t₁, h₁, l₁, m₁⟩, ⟨t₂, h₂, l₂, m₂⟩, -, -⟩ := hR ε hε 0
  exact fvs_start_between G ⟨t₁, h₁, l₁, h₁.2.2, m₁⟩ ⟨t₂, h₂, l₂, h₂.2.2, m₂⟩

/-! ### Shrinking -/

lemma fvs_shrink_aux (G : LP.Good Z Xs) (hR : fvs_RootTypes Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ, IsStart Z σ ∧ -ε < vZ Z σ ∧ σ < ε := by
  by_contra h
  push Not at h
  have h' : ∀ n : ℕ, ∃ σ, IsStart Z σ ∧ σ ∈ Ioo 0 (min ε (1 / ((n : ℝ) + 1))) :=
    fun n => fvs_small_start G hR (lt_min hε (by positivity))
  choose σ hσ hσI using h'
  have hn1 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hlim : Tendsto σ atTop (𝓝 0) :=
    fvs_sq (fun n => by linarith [(hσI n).1, hn1 n])
      (fun n => by linarith [(hσI n).2, min_le_right ε (1 / ((n : ℝ) + 1))])
  have hv : ∀ n, vZ Z (σ n) ≤ -ε := fun n => by
    by_contra hc
    push Not at hc
    exact absurd (h _ (hσ n) hc) (not_le.2 ((hσI n).2.trans_le (min_le_left _ _)))
  have hin : ∀ r ∈ Ico (-ε) 0, InCone Z 0 r := by
    intro r hr
    have hev : ∀ᶠ n in atTop, InCone Z (σ n) r := by
      filter_upwards [hlim.eventually (lt_mem_nhds hr.2)] with n hn
      exact inCone_Icc_vZ G.cont (hσ n).1.1 (bdd_coneSet G.reg _) r ⟨(hv n).trans hr.1, hn.le⟩
    have hZp : Tendsto (fun n => Z (σ n)) atTop (𝓝 (Z 0)) := (G.cont.tendsto 0).comp hlim
    exact ⟨le_of_tendsto ((continuous_fst.tendsto _).comp hZp) (hev.mono fun n hn => hn.1),
      le_of_tendsto ((continuous_snd.tendsto _).comp hZp) (hev.mono fun n hn => hn.2)⟩
  have hc : IsConeTime Z 0 := ⟨-ε, by linarith, fun r hr => by
    rcases eq_or_lt_of_le hr.2 with e | e
    · rw [e]; exact ⟨le_rfl, le_rfl⟩
    · exact hin r ⟨hr.1, e⟩⟩
  exact (G.rat 0 hc 0).1 (by norm_num)

/-! ### The enumeration -/

/-- **FV Lemma 39, enumeration of the run starts** (l.4053-4073). -/
theorem fvs_startEnum {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq} (G : GMS.LP.Good Z Xs)
    (hR : fvs_RootTypes Z) :
    ∃ σ : ℤ → ℝ, GMS.LP.StartEnum Z σ ∧ fvs_Shrink Z σ := by
  have hup : ∀ M, ∃ T, RootC Z T ∧ M < T := fun M => by
    obtain ⟨-, -, ⟨t, ht, -, hMt⟩, -⟩ := hR 1 one_pos M
    exact ⟨t, ht, hMt⟩
  obtain ⟨σ, hmono, hS, honto⟩ := fvs_enum {s | IsStart Z s}
    (fun a b ha => fvs_fin_Icc G.cont G.reg G.dv hup ha.1.2.2)
    (let ⟨σ, hσ, _⟩ := fvs_large_start G hR 0; ⟨σ, hσ⟩)
    (fun a _ => let ⟨σ, hσ, h⟩ := fvs_large_start G hR a; ⟨σ, hσ, h⟩)
    (fun a ha => let ⟨σ, hσ, h⟩ := fvs_small_start G hR ha.1.2.2; ⟨σ, hσ, h.2⟩)
  refine ⟨σ, ⟨hmono, hS, honto⟩, fun ε hε => ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := fvs_shrink_aux G hR hε
  obtain ⟨j, rfl⟩ := honto s hs
  exact ⟨j, h1, h2⟩

end FV
