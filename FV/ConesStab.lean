import FV.ConesReg

/-!
# FV §16: stability of cone data under uniform convergence (proof of Theorem 1.2, items 2–3)

Source: `source/finite_volume_proof_reviewed.tex` l.5766–5850.

* `fvg_st_v_eq`, `fvg_st_u_eq`: for any path `y` and `t ≥ 0`,
  `v_y(t) = max (a_H, a_C)` and `u_y(t) = min (a_H, a_C)`.
* `fvg_stab`: if `zʲ → z` uniformly on `[0,2]`, `t_j → t` and `t_j - v_{zʲ}(t_j) ≥ δ > 0`,
  then `t ∈ (0,2]` is a cone time of `z`, `v`, `u` converge, and directions converge.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

lemma fvg_st_crd_cont (b : Burger) : Continuous (crd b) := by
  cases b <;> first | exact continuous_fst | exact continuous_snd

lemma fvg_st_crd_mono (b : Burger) {x y : ℝ × ℝ} (h : x ≤ y) : crd b x ≤ crd b y := by
  cases b <;> first | exact h.1 | exact h.2

lemma fvg_st_a_bdd (y : ℝ → ℝ × ℝ) (b : Burger) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove ({s | 0 ≤ s ∧ s < t ∧ crd b (y s) < crd b (y t)} ∪ {0}) := by
  refine ⟨t, ?_⟩
  rintro s (hs | hs)
  · exact hs.2.1.le
  · rw [mem_singleton_iff.mp hs]; exact ht

lemma fvg_st_a_nonneg (y : ℝ → ℝ × ℝ) (b : Burger) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ fvg_a y b t :=
  le_csSup (fvg_st_a_bdd y b ht) (Or.inr rfl)

lemma fvg_st_a_le (y : ℝ → ℝ × ℝ) (b : Burger) {t : ℝ} (ht : 0 ≤ t) :
    fvg_a y b t ≤ t := by
  refine csSup_le ⟨0, Or.inr rfl⟩ ?_
  rintro s (hs | hs)
  · exact hs.2.1.le
  · rw [mem_singleton_iff.mp hs]; exact ht

lemma fvg_st_a_ge (y : ℝ → ℝ × ℝ) (b : Burger) {t r : ℝ} (ht : 0 ≤ t) (hr0 : 0 ≤ r)
    (hrt : r < t) (h : crd b (y r) < crd b (y t)) : r ≤ fvg_a y b t :=
  le_csSup (fvg_st_a_bdd y b ht) (Or.inl ⟨hr0, hrt, h⟩)

lemma fvg_st_a_ex (y : ℝ → ℝ × ℝ) (b : Burger) {t c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < fvg_a y b t) : ∃ r, c < r ∧ r < t ∧ crd b (y r) < crd b (y t) := by
  obtain ⟨x, hx | hx, hcx⟩ := exists_lt_of_lt_csSup ⟨0, Or.inr rfl⟩ hc
  · exact ⟨x, hcx, hx.2.1, hx.2.2⟩
  · rw [mem_singleton_iff.mp hx] at hcx; linarith

lemma fvg_st_a_above (y : ℝ → ℝ × ℝ) (b : Burger) {t r : ℝ} (ht : 0 ≤ t)
    (h1 : fvg_a y b t < r) (h2 : r ≤ t) : crd b (y t) ≤ crd b (y r) := by
  by_contra h
  push Not at h
  have h0 := fvg_st_a_nonneg y b ht
  rcases h2.lt_or_eq with h2 | rfl
  · have := fvg_st_a_ge y b ht (by linarith) h2 h; linarith
  · exact lt_irrefl _ h

lemma fvg_st_v_eq (y : ℝ → ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fvg_v y t = max (fvg_a y .H t) (fvg_a y .C t) := by
  have hm0 : 0 ≤ max (fvg_a y .H t) (fvg_a y .C t) :=
    le_max_of_le_left (fvg_st_a_nonneg y _ ht)
  have hK : ∀ s, max (fvg_a y .H t) (fvg_a y .C t) < s → s ≤ t →
      s ∈ {s | 0 ≤ s ∧ s ≤ t ∧ fvg_Cone y s t} := by
    intro s hs hst
    refine ⟨by linarith, hst, fun r hr => Prod.le_def.mpr ⟨?_, ?_⟩⟩
    · exact fvg_st_a_above y .H ht (lt_of_le_of_lt (le_max_left _ _) (hs.trans_le hr.1)) hr.2
    · exact fvg_st_a_above y .C ht (lt_of_le_of_lt (le_max_right _ _) (hs.trans_le hr.1)) hr.2
  have htK : t ∈ {s | 0 ≤ s ∧ s ≤ t ∧ fvg_Cone y s t} :=
    ⟨ht, le_rfl, fun r hr => by rw [le_antisymm hr.2 hr.1]⟩
  have hge : ∀ s ∈ {s | 0 ≤ s ∧ s ≤ t ∧ fvg_Cone y s t},
      max (fvg_a y .H t) (fvg_a y .C t) ≤ s := by
    rintro s ⟨hs0, hst, hc⟩
    refine max_le ?_ ?_ <;>
    · by_contra h
      push Not at h
      obtain ⟨r, hsr, hrt, hr⟩ := fvg_st_a_ex y _ hs0 h
      exact absurd (fvg_st_crd_mono _ (hc r ⟨hsr.le, hrt.le⟩)) (not_le.mpr hr)
  have hbdd : BddBelow {s | 0 ≤ s ∧ s ≤ t ∧ fvg_Cone y s t} := ⟨0, fun s hs => hs.1⟩
  unfold fvg_v
  refine le_antisymm ?_ (le_csInf ⟨t, htK⟩ hge)
  by_contra h
  push Not at h
  have h1 := csInf_le hbdd htK
  have h2 := csInf_le hbdd (hK ((max (fvg_a y .H t) (fvg_a y .C t) +
    sInf {s | 0 ≤ s ∧ s ≤ t ∧ fvg_Cone y s t}) / 2) (by linarith) (by linarith))
  linarith

lemma fvg_st_cone_of_v (y : ℝ → ℝ × ℝ) {t r : ℝ} (ht : 0 ≤ t) (h1 : fvg_v y t < r)
    (h2 : r ≤ t) : y t ≤ y r := by
  rw [fvg_st_v_eq y ht] at h1
  exact Prod.le_def.mpr ⟨fvg_st_a_above y .H ht ((le_max_left _ _).trans_lt h1) h2,
    fvg_st_a_above y .C ht ((le_max_right _ _).trans_lt h1) h2⟩

lemma fvg_st_v_mem (y : ℝ → ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    fvg_v y t ∈ Icc (0 : ℝ) 2 := by
  rw [fvg_st_v_eq y ht]
  exact ⟨le_max_of_le_left (fvg_st_a_nonneg y _ ht),
    max_le ((fvg_st_a_le y _ ht).trans ht2) ((fvg_st_a_le y _ ht).trans ht2)⟩

lemma fvg_st_u_eq (y : ℝ → ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fvg_u y t = min (fvg_a y .H t) (fvg_a y .C t) := by
  have hH0 := fvg_st_a_nonneg y .H ht
  have hC0 := fvg_st_a_nonneg y .C ht
  unfold fvg_u
  set U := ({s | 0 ≤ s ∧ s < t ∧ (∃ r ∈ Icc s t, (y r).1 < (y t).1) ∧
      ∃ r ∈ Icc s t, (y r).2 < (y t).2} ∪ {0} : Set ℝ) with hU
  have hup : ∀ x ∈ U, x ≤ min (fvg_a y .H t) (fvg_a y .C t) := by
    rintro x (⟨hx0, hxt, ⟨r1, hr1, h1⟩, ⟨r2, hr2, h2⟩⟩ | hx)
    · have hr1t : r1 < t := lt_of_le_of_ne hr1.2 (by rintro rfl; exact lt_irrefl _ h1)
      have hr2t : r2 < t := lt_of_le_of_ne hr2.2 (by rintro rfl; exact lt_irrefl _ h2)
      exact le_min (hr1.1.trans (fvg_st_a_ge y .H ht (hx0.trans hr1.1) hr1t h1))
        (hr2.1.trans (fvg_st_a_ge y .C ht (hx0.trans hr2.1) hr2t h2))
    · rw [mem_singleton_iff.mp hx]; exact le_min hH0 hC0
  refine le_antisymm (csSup_le ⟨0, Or.inr rfl⟩ hup) ?_
  by_contra h
  push Not at h
  have hbdd : BddAbove U := ⟨_, hup⟩
  have hc0 : 0 ≤ sSup U := le_csSup hbdd (Or.inr rfl)
  obtain ⟨r1, hc1, hr1t, h1⟩ := fvg_st_a_ex y .H hc0 (h.trans_le (min_le_left _ _))
  obtain ⟨r2, hc2, hr2t, h2⟩ := fvg_st_a_ex y .C hc0 (h.trans_le (min_le_right _ _))
  have hmem : min r1 r2 ∈ U := Or.inl ⟨le_min (hc0.trans hc1.le) (hc0.trans hc2.le),
    min_lt_of_left_lt hr1t, ⟨r1, ⟨min_le_left _ _, hr1t.le⟩, h1⟩,
    ⟨r2, ⟨min_le_right _ _, hr2t.le⟩, h2⟩⟩
  exact absurd (le_csSup hbdd hmem) (not_le.mpr (lt_min hc1 hc2))

lemma fvg_st_a_crd {y : ℝ → ℝ × ℝ} (hy : Continuous y) (b : Burger) {t : ℝ} (ht : 0 ≤ t)
    (h : 0 < fvg_a y b t) : crd b (y (fvg_a y b t)) ≤ crd b (y t) := by
  have hm := csSup_mem_closure ⟨0, Or.inr rfl⟩ (fvg_st_a_bdd y b ht)
  rw [closure_union, closure_singleton] at hm
  rcases hm with hm | hm
  · have hcl : closure {s | 0 ≤ s ∧ s < t ∧ crd b (y s) < crd b (y t)} ⊆
        {s | crd b (y s) ≤ crd b (y t)} :=
      closure_minimal (fun s hs => hs.2.2.le)
        (isClosed_le ((fvg_st_crd_cont b).comp hy) continuous_const)
    exact hcl hm
  · exact absurd (mem_singleton_iff.mp hm) h.ne'

lemma fvg_st_conv {z : ℝ → ℝ × ℝ} (hz : Continuous z) {zj : ℕ → ℝ → ℝ × ℝ}
    (hconv : ∀ ε > 0, ∀ᶠ j in atTop, ∀ s ∈ Icc (0 : ℝ) 2, dist (zj j s) (z s) < ε)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {p : ℕ → ℝ} {p0 : ℝ}
    (hp : Tendsto p atTop (𝓝 p0)) (hp2 : ∀ᶠ k in atTop, p k ∈ Icc (0 : ℝ) 2) :
    Tendsto (fun k => zj (ψ k) (p k)) atTop (𝓝 (z p0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := hψ.eventually (hconv (ε / 2) (by linarith))
  have h2 := Metric.tendsto_nhds.mp ((hz.tendsto p0).comp hp) (ε / 2) (by linarith)
  filter_upwards [h1, h2, hp2] with k hk1 hk2 hk3
  calc dist (zj (ψ k) (p k)) (z p0)
      ≤ dist (zj (ψ k) (p k)) (z (p k)) + dist (z (p k)) (z p0) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hk1 _ hk3) hk2
    _ = ε := by ring

lemma fvg_st_noLim {z : ℝ → ℝ × ℝ} {D : Set ℝ} {S : Set (ℝ × ℝ)} (hR : fvg_Reg z D S)
    (b : Burger) {t t' s : ℝ} (ht2 : t ≤ 2) (ht' : 0 < t') (ht't : t' < t)
    (hcone : fvg_Cone z t' t) (hαs : fvg_a z b t < s) (hst : s < t)
    (hle : crd b (z s) ≤ crd b (z t)) : False := by
  have ht0 : 0 ≤ t := by linarith
  have hα0 := fvg_st_a_nonneg z b ht0
  have hge : ∀ r ∈ Ioo (fvg_a z b t) t, crd b (z t) ≤ crd b (z r) :=
    fun r hr => fvg_st_a_above z b ht0 hr.1 hr.2.le
  have heq : crd b (z s) = crd b (z t) := le_antisymm hle (hge s ⟨hαs, hst⟩)
  rcases ht2.lt_or_eq with ht2 | rfl
  · have hloc : IsLocalMin (fun r => crd b (z r)) s :=
      Filter.mem_of_superset (Ioo_mem_nhds hαs hst) fun r hr => heq.le.trans (hge r hr)
    have hcin : fva_ConeIn z 0 t := ⟨t', ht', ht't, fun r hr => Prod.le_def.mp (hcone r hr)⟩
    obtain ⟨hH, hC⟩ := hR.avoid s t (by linarith) hst ht2 hcin
    cases b
    all_goals first | exact hH hloc heq | exact hC hloc heq
  · have hp := hR.pos s ⟨by linarith, hst⟩
    rw [hR.two] at heq
    cases b <;> simp [crd] at heq <;> linarith [hp.1, hp.2]

/-- **Stability of cone data** (proof of Theorem 1.2, assertion 3 and the forward half of
assertion 2; paper l.5766–5850). -/
theorem fvg_stab {z : ℝ → ℝ × ℝ} {D : Set ℝ} {S : Set (ℝ × ℝ)} (hR : fvg_Reg z D S)
    {zj : ℕ → ℝ → ℝ × ℝ} (hzc : ∀ j, Continuous (zj j)) (hz0 : ∀ j, zj j 0 = 0)
    (hconv : ∀ ε > 0, ∀ᶠ j in atTop, ∀ s ∈ Icc (0 : ℝ) 2, dist (zj j s) (z s) < ε)
    {tj : ℕ → ℝ} {t δ : ℝ} (htj : ∀ j, tj j ∈ Icc (0 : ℝ) 2) (ht : Tendsto tj atTop (𝓝 t))
    (hδ : 0 < δ) (hgap : ∀ᶠ j in atTop, δ ≤ tj j - fvg_v (zj j) (tj j)) :
    t ∈ Ioc (0 : ℝ) 2 ∧ fvg_IsCT z t ∧
    Tendsto (fun j => fvg_v (zj j) (tj j)) atTop (𝓝 (fvg_v z t)) ∧
    Tendsto (fun j => fvg_u (zj j) (tj j)) atTop (𝓝 (fvg_u z t)) ∧
    ∀ᶠ j in atTop, ∀ b, crd b (zj j (fvg_v (zj j) (tj j))) = crd b (zj j (tj j)) →
      fvg_Dir z t b := by
  have h0 : ∀ j, 0 ≤ tj j := fun j => (htj j).1
  have h2 : ∀ j, tj j ≤ 2 := fun j => (htj j).2
  have ht02 : t ∈ Icc (0 : ℝ) 2 := isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall htj)
  have hvj : ∀ j, fvg_v (zj j) (tj j) =
      max (fvg_a (zj j) .H (tj j)) (fvg_a (zj j) .C (tj j)) := fun j => fvg_st_v_eq _ (h0 j)
  have hgap' : ∀ᶠ j in atTop, ∀ b, fvg_a (zj j) b (tj j) ≤ tj j - δ := hgap.mono fun j hj b => by
    rw [hvj j] at hj
    cases b
    all_goals first | exact (le_max_left _ _).trans (by linarith) |
      exact (le_max_right _ _).trans (by linarith)
  have hδt : δ ≤ t := ge_of_tendsto ht (hgap'.mono fun j hj => by
    linarith [hj .H, fvg_st_a_nonneg (zj j) .H (h0 j)])
  have ht0 : 0 < t := by linarith
  have hT := fvg_st_conv hR.cont hconv tendsto_id ht (Eventually.of_forall htj)
  have hcone : fvg_Cone z (t - δ / 2) t := by
    intro r hr
    have hrj : Tendsto (fun j => min r (tj j)) atTop (𝓝 r) := by
      have := (tendsto_const_nhds (x := r)).min ht
      rwa [min_eq_left hr.2] at this
    have hB := fvg_st_conv hR.cont hconv tendsto_id hrj (Eventually.of_forall fun j =>
      ⟨le_min (by linarith [hr.1]) (h0 j), (min_le_right _ _).trans (h2 j)⟩)
    refine le_of_tendsto_of_tendsto hT hB ?_
    have hev : ∀ᶠ j in atTop, tj j < t + δ / 2 := ht.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hgap, hev] with j hj hj'
    exact fvg_st_cone_of_v (zj j) (h0 j) (lt_min (by linarith [hr.1]) (by linarith))
      (min_le_right _ _)
  have hlow : ∀ b, ∀ c < fvg_a z b t, ∀ᶠ j in atTop, c < fvg_a (zj j) b (tj j) := by
    intro b c hc
    rcases lt_or_ge c 0 with hc0 | hc0
    · exact Eventually.of_forall fun j => hc0.trans_le (fvg_st_a_nonneg _ _ (h0 j))
    obtain ⟨x, hcx, hxt, hx⟩ := fvg_st_a_ex z b hc0 hc
    have hx2 : x ∈ Icc (0 : ℝ) 2 := ⟨by linarith, by linarith [ht02.2]⟩
    have hB := fvg_st_conv hR.cont hconv tendsto_id (tendsto_const_nhds (x := x))
      (Eventually.of_forall fun _ => hx2)
    have hC : Tendsto (fun j => crd b (zj j (tj j)) - crd b (zj j x)) atTop
        (𝓝 (crd b (z t) - crd b (z x))) :=
      (((fvg_st_crd_cont b).tendsto _).comp hT).sub (((fvg_st_crd_cont b).tendsto _).comp hB)
    filter_upwards [hC.eventually (lt_mem_nhds (sub_pos.mpr hx)),
      ht.eventually (lt_mem_nhds hxt)] with j hj hj'
    exact hcx.trans_le (fvg_st_a_ge _ _ (h0 j) (by linarith) hj' (sub_pos.mp hj))
  have ha : ∀ b, Tendsto (fun j => fvg_a (zj j) b (tj j)) atTop (𝓝 (fvg_a z b t)) := by
    intro b
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨s, -, ms, hms, hlim⟩ := tendsto_subseq_of_bounded
      (x := fun k => fvg_a (zj (ns k)) b (tj (ns k))) (Metric.isBounded_Icc (0 : ℝ) 2)
      (fun k => ⟨fvg_st_a_nonneg _ _ (h0 _), (fvg_st_a_le _ _ (h0 _)).trans (h2 _)⟩)
    refine ⟨ms, ?_⟩
    have hψ : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms.tendsto_atTop
    have hlim' : Tendsto (fun k => fvg_a (zj (ns (ms k))) b (tj (ns (ms k)))) atTop (𝓝 s) :=
      hlim
    suffices hse : s = fvg_a z b t by rw [← hse]; exact hlim'
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have hα0 := fvg_st_a_nonneg z b ht02.1
      have htψ : Tendsto (fun k => tj (ns (ms k))) atTop (𝓝 t) := ht.comp hψ
      have hst : s ≤ t - δ := le_of_tendsto_of_tendsto hlim' (htψ.sub_const δ)
        ((hψ.eventually hgap').mono fun k hk => hk b)
      have hpos : ∀ᶠ k in atTop, 0 < fvg_a (zj (ns (ms k))) b (tj (ns (ms k))) :=
        (hlim'.eventually (lt_mem_nhds hlt)).mono fun k hk => hα0.trans_lt hk
      have hA := fvg_st_conv hR.cont hconv hψ hlim' (Eventually.of_forall fun k =>
        ⟨fvg_st_a_nonneg _ _ (h0 _), (fvg_st_a_le _ _ (h0 _)).trans (h2 _)⟩)
      have hB := fvg_st_conv hR.cont hconv hψ htψ (Eventually.of_forall fun k => htj _)
      have hle : crd b (z s) ≤ crd b (z t) :=
        le_of_tendsto_of_tendsto (((fvg_st_crd_cont b).tendsto _).comp hA)
          (((fvg_st_crd_cont b).tendsto _).comp hB)
          (hpos.mono fun k hk => fvg_st_a_crd (hzc _) b (h0 _) hk)
      exact fvg_st_noLim hR b ht02.2 (t' := t - δ / 2) (by linarith) (by linarith) hcone hlt
        (by linarith) hle
    · by_contra hlt
      push Not at hlt
      have := ge_of_tendsto hlim'
        ((hψ.eventually (hlow b ((s + fvg_a z b t) / 2) (by linarith))).mono fun k hk => hk.le)
      linarith
  have hv : Tendsto (fun j => fvg_v (zj j) (tj j)) atTop (𝓝 (fvg_v z t)) := by
    rw [show (fun j => fvg_v (zj j) (tj j)) = _ from funext hvj, fvg_st_v_eq z ht02.1]
    exact (ha _).max (ha _)
  have hu : Tendsto (fun j => fvg_u (zj j) (tj j)) atTop (𝓝 (fvg_u z t)) := by
    rw [show (fun j => fvg_u (zj j) (tj j)) = _ from funext fun j => fvg_st_u_eq _ (h0 j),
      fvg_st_u_eq z ht02.1]
    exact (ha _).min (ha _)
  have hdir : ∀ b, ∀ᶠ j in atTop,
      crd b (zj j (fvg_v (zj j) (tj j))) = crd b (zj j (tj j)) → fvg_Dir z t b := by
    intro b
    by_cases hQ : fvg_Dir z t b
    · exact Eventually.of_forall fun _ _ => hQ
    have hA := fvg_st_conv hR.cont hconv tendsto_id hv
      (Eventually.of_forall fun j => fvg_st_v_mem _ (h0 j) (h2 j))
    have hC := (((fvg_st_crd_cont b).tendsto _).comp hA).sub
      (((fvg_st_crd_cont b).tendsto _).comp hT)
    filter_upwards [hC.eventually_ne (sub_ne_zero.mpr hQ)] with j hj hP
    exact absurd (sub_eq_zero.mpr hP) hj
  refine ⟨⟨ht0, ht02.2⟩, ⟨ht0, t - δ / 2, by linarith, by linarith, hcone⟩, hv, hu, ?_⟩
  filter_upwards [hdir .H, hdir .C] with j hH hC b
  cases b
  all_goals first | exact hH | exact hC

end FV
