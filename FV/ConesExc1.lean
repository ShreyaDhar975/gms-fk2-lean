import FV.ConesReg
import FV.BrownianA2

/-!
# FV §16: pathwise lemmas for `fvg_reg_ae` (stopped/post paths, first times as stopping times)
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

lemma fvg_ex_stop_eq {h : ℝ} (w : PathL) {s : ℝ} (hs0 : 0 ≤ s) (hsh : s ≤ h) :
    fvg_stop h w s = w s := by
  show w (max 0 (min s h)) = w s
  rw [min_eq_left hsh, max_eq_right hs0]

lemma fvg_ex_post_eq {q h : ℝ} (f : fvx_E 2) {s : ℝ} (hs0 : 0 ≤ s) (hsh : s ≤ h) :
    fvg_post q h f s = fvg_path f (q + s) - fvg_path f q := by
  show fvx_ev two_pos (q + max 0 (min s h)) f - fvx_ev two_pos q f = _
  rw [min_eq_left hsh, max_eq_right hs0]; rfl

lemma fvg_ex_post_eq' {q h : ℝ} (f : fvx_E 2) {x : ℝ} (h0 : q ≤ x) (h1 : x ≤ q + h) :
    fvg_post q h f (x - q) = fvg_path f x - fvg_path f q := by
  rw [fvg_ex_post_eq f (by linarith) (by linarith), add_sub_cancel]

/-! ## Level avoidance under congruence and shifts -/

lemma fvg_ex_avoid_congr {Z W : ℝ → ℝ × ℝ} {a b : ℝ} (hEq : EqOn Z W (Ioo a b))
    (H : fva_LevelAvoidOn Z a b) : fva_LevelAvoidOn W a b := by
  intro u t hu hut htb ⟨t', ht', ht't, hc⟩
  have hu' : u ∈ Ioo a b := ⟨hu, hut.trans htb⟩
  have htt : t ∈ Ioo a b := ⟨hu.trans hut, htb⟩
  have hc' : fva_ConeIn Z a t := ⟨t', ht', ht't, fun s hs => by
    have := hc s hs
    unfold InCone at *
    rwa [hEq ⟨ht'.trans_le hs.1, hs.2.trans_lt htb⟩, hEq htt]⟩
  obtain ⟨h1, h2⟩ := H u t hu hut htb hc'
  have hev : W =ᶠ[𝓝 u] Z := (eventuallyEq_of_mem (Ioo_mem_nhds hu hu'.2) hEq).symm
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [← hEq hu', ← hEq htt]
    exact h1 (hm.congr (hev.fun_comp Prod.fst))
  · rw [← hEq hu', ← hEq htt]
    exact h2 (hm.congr (hev.fun_comp Prod.snd))

lemma fvg_ex_avoid_shift {z : ℝ → ℝ × ℝ} {q h : ℝ} {c : ℝ × ℝ}
    (H : fva_LevelAvoidOn (fun x => z (q + x) - c) 0 h) : fva_LevelAvoidOn z q (q + h) := by
  intro u t hu hut ht ⟨t', ht', ht't, hc⟩
  have hT : Tendsto (fun r => q + r) (𝓝 (u - q)) (𝓝 u) := by
    have hc : Continuous (fun r : ℝ => q + r) := by fun_prop
    simpa using hc.tendsto (u - q)
  have key := H (u - q) (t - q) (by linarith) (by linarith) (by linarith)
    ⟨t' - q, by linarith, by linarith, fun s hs => by
      have := hc (q + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      unfold InCone at *
      simp only [Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right, add_sub_cancel]
      exact this⟩
  simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel, ne_eq, sub_left_inj] at key
  refine ⟨fun hm => key.1 ?_, fun hm => key.2 ?_⟩
  · show ∀ᶠ y in 𝓝 (u - q), _ ≤ _
    filter_upwards [hT.eventually hm] with y hy
    simp only [add_sub_cancel, sub_le_sub_iff_right]
    exact hy
  · show ∀ᶠ y in 𝓝 (u - q), _ ≤ _
    filter_upwards [hT.eventually hm] with y hy
    simp only [add_sub_cancel, sub_le_sub_iff_right]
    exact hy

/-! ## Window properties of the stopped BM / post paths -/

/-- Strictness + non-return of cone intervals inside `(0,h)`. -/
def fvg_ex_PS (h : ℝ) (w : PathL) : Prop :=
  ∀ s t, 0 < s → s < t → t < h → (∀ r ∈ Icc s t, w t ≤ w r) →
    (∀ u ∈ Ioo s t, (w t).1 < (w u).1 ∧ (w t).2 < (w u).2) ∧ w s ≠ w t

/-- Records right after time `0`. -/
def fvg_ex_PR (h : ℝ) (w : PathL) : Prop :=
  ∀ ε > 0, ε ≤ h → ∃ t ∈ Ioo 0 ε, ∀ s ∈ Ico 0 t, (w t).1 < (w s).1 ∧ (w t).2 < (w s).2

/-- Reversed records just before time `h`. -/
def fvg_ex_PN (h : ℝ) (w : PathL) : Prop :=
  ∀ ε > 0, ∃ a ∈ Ioo (h - ε) h, 0 < a ∧ ∀ s ∈ Ioc a h, (w a).1 < (w s).1 ∧ (w a).2 < (w s).2

/-- Almost sure property of the stopped correlated BM. -/
def fvg_ex_BMas (p : unitInterval) (h : ℝ) (Φ : PathL → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ Z : Ω → PathL, IsCorrBM P p Z → ∀ᵐ ω ∂P, Φ (fvg_stop h (Z ω))

lemma fvg_ex_BM_S (hWil : Imported.WilliamsReversal) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (h : ℝ) : fvg_ex_BMas p h (fvg_ex_PS h) := by
  intro Ω _ P _ Z hZ
  filter_upwards [fva2d_cone_strict hWil hp0 hp1 hZ, fva9_nonReturn hWK hRS P p hp0 hp1 Z hZ]
    with ω h1 h2
  intro s t hs hst hth hc
  have e : ∀ r ∈ Icc s t, fvg_stop h (Z ω) r = Z ω r := fun r hr =>
    fvg_ex_stop_eq _ (by linarith [hr.1]) (by linarith [hr.2])
  have et := e t ⟨hst.le, le_rfl⟩
  have hc' : ∀ r ∈ Icc s t, InCone (Z ω) t r := fun r hr => by
    have := hc r hr
    rw [e r hr, et] at this
    exact Prod.le_def.1 this
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [e u ⟨hu.1.le, hu.2.le⟩, et]
    exact h1 s t hs hst hc' u hu
  · rw [e s ⟨le_rfl, hst.le⟩, et]
    intro heq
    exact h2 h s t hs hst hth heq hc'

lemma fvg_ex_BM_A (hWil : Imported.WilliamsReversal) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (h : ℝ) :
    fvg_ex_BMas p h (fun w => fva_LevelAvoidOn w 0 h) := by
  intro Ω _ P _ Z hZ
  filter_upwards [fva2d_levelAvoid hWil hp0 hp1 hZ] with ω h1
  exact fvg_ex_avoid_congr (fun x hx => (fvg_ex_stop_eq _ hx.1.le hx.2.le).symm) (h1 h)

lemma fvg_ex_BM_R (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (h : ℝ) : fvg_ex_BMas p h (fvg_ex_PR h) := by
  intro Ω _ P _ Z hZ
  filter_upwards [fva_records hWil CTE Blu hp0 hp1 hZ] with ω h1
  intro ε hε hεh
  obtain ⟨t, ht, hs, -⟩ := h1 ε hε
  refine ⟨t, ht, fun s hs' => ?_⟩
  rw [fvg_ex_stop_eq _ ht.1.le (ht.2.le.trans hεh),
    fvg_ex_stop_eq _ hs'.1 ((hs'.2.trans ht.2).le.trans hεh)]
  exact hs s hs'

lemma fvg_ex_BM_N (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {h : ℝ} (hh : 0 < h) : fvg_ex_BMas p h (fvg_ex_PN h) := by
  intro Ω _ P _ Z hZ
  filter_upwards [fva2r_records_rev (fva2d_firstPassageDip hWil) CTE Blu hp0 hp1 hZ hh]
    with ω h1
  intro ε hε
  obtain ⟨a, ha, ha0, hs⟩ := h1 ε hε
  refine ⟨a, ha, ha0, fun s hs' => ?_⟩
  rw [fvg_ex_stop_eq _ ha0.le ha.2.le, fvg_ex_stop_eq _ (ha0.trans hs'.1).le hs'.2]
  exact hs s hs'

/-! ## Pathwise consequences on the excursion path -/

lemma fvg_ex_rec_of {f : fvx_E 2} {q h : ℝ} (hh : 0 < h) (H : fvg_ex_PR h (fvg_post q h f)) :
    ∀ ε > 0, ∃ t ∈ Ioo q (q + ε), ∀ s ∈ Ico q t,
      (fvg_path f t).1 < (fvg_path f s).1 ∧ (fvg_path f t).2 < (fvg_path f s).2 := by
  intro ε hε
  obtain ⟨t, ht, hs⟩ := H (min ε h) (lt_min hε hh) (min_le_right _ _)
  have htε := min_le_left ε h
  have hth := min_le_right ε h
  refine ⟨q + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun s hs' => ?_⟩
  have := hs (s - q) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  rw [fvg_ex_post_eq f ht.1.le (by linarith [ht.2]),
    fvg_ex_post_eq' f hs'.1 (by linarith [hs'.2, ht.2])] at this
  simpa only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right] using this

lemma fvg_ex_notCT_of {f : fvx_E 2} {q : ℝ} (hq : 0 < q)
    (H : fvg_ex_PN (q / 2) (fvg_post (q / 2) (q / 2) f)) :
    ∀ ε > 0, ∃ s ∈ Ioo (q - ε) q,
      (fvg_path f s).1 < (fvg_path f q).1 ∧ (fvg_path f s).2 < (fvg_path f q).2 := by
  intro ε hε
  obtain ⟨a, ha, ha0, hs⟩ := H ε hε
  refine ⟨q / 2 + a, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_⟩
  have := hs (q / 2) ⟨ha.2, le_rfl⟩
  rw [fvg_ex_post_eq f ha0.le ha.2.le, fvg_ex_post_eq f (by linarith) le_rfl,
    add_halves] at this
  simpa only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right] using this

lemma fvg_ex_strict_of {f : fvx_E 2}
    (H : ∀ q h : ℚ, 0 < (q : ℝ) → 0 < (h : ℝ) → (q : ℝ) + h < 2 →
      fvg_ex_PS h (fvg_post q h f)) :
    ∀ s t, 0 < s → s < t → t < 2 → fvg_Cone (fvg_path f) s t →
      (∀ r ∈ Ioo s t, (fvg_path f t).1 < (fvg_path f r).1 ∧
        (fvg_path f t).2 < (fvg_path f r).2) ∧ fvg_path f s ≠ fvg_path f t := by
  intro s t hs hst ht hc
  obtain ⟨q, hq0, hqs⟩ := exists_rat_btwn hs
  obtain ⟨h, hh1, hh2⟩ := exists_rat_btwn (show t - q < 2 - q by linarith)
  have e : ∀ x : ℝ, (q : ℝ) ≤ x → x ≤ t →
      fvg_post q h f (x - q) = fvg_path f x - fvg_path f q :=
    fun x h0 h1 => fvg_ex_post_eq' f h0 (by linarith)
  obtain ⟨h1, h2⟩ := H q h hq0 (by linarith) (by linarith) (s - q) (t - q) (by linarith)
    (by linarith) hh1 (fun r hr => by
      have hr' : r = (q + r) - q := by ring
      rw [hr', e (q + r) (by linarith [hr.1]) (by linarith [hr.2]), e t (by linarith) le_rfl]
      exact sub_le_sub_right (hc _ ⟨by linarith [hr.1], by linarith [hr.2]⟩) _)
  refine ⟨fun r hr => ?_, fun heq => h2 ?_⟩
  · have := h1 (r - q) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [e t (by linarith) le_rfl, e r (by linarith [hr.1]) hr.2.le] at this
    simpa only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right] using this
  · rw [e s (by linarith) hst.le, e t (by linarith) le_rfl, heq]

lemma fvg_ex_avoid_of {f : fvx_E 2}
    (H : ∀ q h : ℚ, 0 < (q : ℝ) → 0 < (h : ℝ) → (q : ℝ) + h < 2 →
      fva_LevelAvoidOn (fvg_post q h f) 0 h) :
    fva_LevelAvoidOn (fvg_path f) 0 2 := by
  intro u t hu hut ht ⟨t', ht', ht't, hc⟩
  obtain ⟨q, hq0, hqs⟩ := exists_rat_btwn (lt_min hu ht')
  have hqu := hqs.trans_le (min_le_left _ _)
  have hqt' := hqs.trans_le (min_le_right _ _)
  obtain ⟨h, hh1, hh2⟩ := exists_rat_btwn (show t - q < 2 - q by linarith)
  have L := fvg_ex_avoid_shift (c := fvg_path f q)
    (fvg_ex_avoid_congr (fun x hx => fvg_ex_post_eq f hx.1.le hx.2.le)
      (H q h hq0 (by linarith) (by linarith)))
  exact L u t hqu hut (by linarith) ⟨t', hqt', ht't, hc⟩

/-! ## The first times `τ^{a,r}` -/

lemma fvg_ex_tau_bdd (z : ℝ → ℝ × ℝ) (a r : ℝ) :
    ∀ x ∈ {t | max a r ≤ t ∧ t ≤ 2 ∧ fvg_Cone z (t - r) t} ∪ {2}, min (max a r) 2 ≤ x := by
  rintro x (hx | hx)
  · exact min_le_of_left_le hx.1
  · rw [mem_singleton_iff.1 hx]; exact min_le_right _ _

lemma fvg_ex_tau_le (z : ℝ → ℝ × ℝ) (a r : ℝ) {u : ℝ} (hu : max a r ≤ u) (hu2 : u ≤ 2)
    (hc : fvg_Cone z (u - r) u) : fvg_tau z 2 a r ≤ u :=
  csInf_le ⟨_, fvg_ex_tau_bdd z a r⟩ (mem_union_left _ ⟨hu, hu2, hc⟩)

lemma fvg_ex_tau_ge (z : ℝ → ℝ × ℝ) (a r : ℝ) : min (max a r) 2 ≤ fvg_tau z 2 a r :=
  le_csInf ⟨2, mem_union_right _ rfl⟩ (fvg_ex_tau_bdd z a r)

lemma fvg_ex_cone_iff {z : ℝ → ℝ × ℝ} {r t : ℝ} (hr : 0 ≤ r) :
    fvg_Cone z (t - r) t ↔ ∀ θ ∈ Icc (0 : ℝ) 1, z t ≤ z (t - r * θ) := by
  constructor
  · intro hc θ hθ
    exact hc _ ⟨by nlinarith [hθ.2], by nlinarith [hθ.1]⟩
  · intro H x hx
    rcases hr.eq_or_lt with h0 | h0
    · subst h0
      have : x = t := le_antisymm hx.2 (by linarith [hx.1])
      have := H 0 ⟨le_rfl, zero_le_one⟩
      simp_all
    · have := H ((t - x) / r) ⟨div_nonneg (by linarith [hx.2]) h0.le,
        (div_le_one h0).2 (by linarith [hx.1])⟩
      rwa [mul_div_cancel₀ _ h0.ne', sub_sub_cancel] at this

lemma fvg_ex_tau_mem {z : ℝ → ℝ × ℝ} (hz : Continuous z) {a r : ℝ} (hr : 0 ≤ r)
    (h : fvg_tau z 2 a r < 2) :
    max a r ≤ fvg_tau z 2 a r ∧ fvg_Cone z (fvg_tau z 2 a r - r) (fvg_tau z 2 a r) := by
  set A := {t | max a r ≤ t ∧ t ≤ 2 ∧ fvg_Cone z (t - r) t} with hA
  have hne : A.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have : fvg_tau z 2 a r = 2 := by
      unfold fvg_tau; rw [← hA, hne, empty_union, csInf_singleton]
    linarith
  have hcl : IsClosed A := by
    have : A = Icc (max a r) 2 ∩ ⋂ θ ∈ Icc (0 : ℝ) 1, {t | z t ≤ z (t - r * θ)} := by
      ext t; simp only [hA, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_iInter, fvg_ex_cone_iff hr]
      tauto
    rw [this]
    exact isClosed_Icc.inter (isClosed_biInter fun θ _ =>
      isClosed_le hz (hz.comp (continuous_id.sub continuous_const)))
  have hbdd : BddBelow A := ⟨max a r, fun x hx => hx.1⟩
  have hm := hcl.csInf_mem hne hbdd
  have heq : fvg_tau z 2 a r = sInf A := by
    apply le_antisymm
    · exact csInf_le ⟨_, fvg_ex_tau_bdd z a r⟩ (mem_union_left _ hm)
    · refine le_csInf ⟨2, mem_union_right _ rfl⟩ ?_
      rintro x (hx | hx)
      · exact csInf_le hbdd hx
      · rw [mem_singleton_iff.1 hx]; exact hm.2.1
  rw [heq]; exact ⟨hm.1, hm.2.2⟩

/-- The detector predicate: a cone time of duration `≥ r` in `[max a r, t]`. -/
def fvg_ex_C (a r t : ℝ) (f : fvx_E 2) : Prop :=
  ∃ u, max a r ≤ u ∧ u ≤ t ∧ fvg_Cone (fvg_path f) (u - r) u

lemma fvg_ex_tau_le_iff {a r t : ℝ} (hr : 0 ≤ r) (ht : t < 2) (f : fvx_E 2) :
    fvg_tau (fvg_path f) 2 a r ≤ t ↔ fvg_ex_C a r t f := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := fvg_ex_tau_mem (fvx_ev_time_continuous two_pos f) hr (h.trans_lt ht)
    exact ⟨_, h1, h, h2⟩
  · rintro ⟨u, hu, hut, hc⟩
    exact (fvg_ex_tau_le _ a r hu (by linarith) hc).trans hut

lemma fvg_ex_C_closed {a r t : ℝ} (hr : 0 ≤ r) : IsClosed {f : fvx_E 2 | fvg_ex_C a r t f} := by
  let K := Icc (max a r) t
  have : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_Icc
  have : {f : fvx_E 2 | fvg_ex_C a r t f} = Prod.fst '' {p : fvx_E 2 × K |
      ∀ θ ∈ Icc (0 : ℝ) 1, fvx_ev two_pos p.2.1 p.1 ≤ fvx_ev two_pos (p.2.1 - r * θ) p.1} := by
    ext f; constructor
    · rintro ⟨u, hu1, hu2, hc⟩
      exact ⟨(f, ⟨u, hu1, hu2⟩), (fvg_ex_cone_iff hr).1 hc, rfl⟩
    · rintro ⟨⟨g, u⟩, hp, rfl⟩
      exact ⟨u.1, u.2.1, u.2.2, (fvg_ex_cone_iff hr).2 hp⟩
  rw [this]
  refine isClosedMap_fst_of_compactSpace _ ?_
  have hc : ∀ c : ℝ, Continuous fun p : fvx_E 2 × K => fvx_ev two_pos (p.2.1 - c) p.1 := by
    intro c
    show Continuous fun p : fvx_E 2 × K => p.1 (projIcc 0 2 two_pos.le (p.2.1 - c))
    exact continuous_eval.comp
      (f := fun p : fvx_E 2 × K => (p.1, projIcc (0 : ℝ) 2 two_pos.le (p.2.1 - c))) (by fun_prop)
  have : {p : fvx_E 2 × K |
      ∀ θ ∈ Icc (0 : ℝ) 1, fvx_ev two_pos p.2.1 p.1 ≤ fvx_ev two_pos (p.2.1 - r * θ) p.1} =
      ⋂ θ ∈ Icc (0 : ℝ) 1, {p : fvx_E 2 × K |
        fvx_ev two_pos (p.2.1 - 0) p.1 ≤ fvx_ev two_pos (p.2.1 - r * θ) p.1} := by
    ext; simp
  rw [this]
  exact isClosed_biInter fun θ _ => isClosed_le (hc 0) (hc _)

lemma fvg_ex_tau_meas {a r : ℝ} (hr : 0 ≤ r) :
    Measurable fun f : fvx_E 2 => fvg_tau (fvg_path f) 2 a r := by
  refine measurable_of_Iic fun t => ?_
  rcases lt_or_ge t 2 with ht | ht
  · have : (fun f : fvx_E 2 => fvg_tau (fvg_path f) 2 a r) ⁻¹' Iic t =
        {f | fvg_ex_C a r t f} := by
      ext f; exact fvg_ex_tau_le_iff hr ht f
    rw [this]; exact (fvg_ex_C_closed hr).measurableSet
  · have : (fun f : fvx_E 2 => fvg_tau (fvg_path f) 2 a r) ⁻¹' Iic t = univ := by
      ext f
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (csInf_le ⟨_, fvg_ex_tau_bdd _ a r⟩ (mem_union_right _ rfl)).trans ht
    rw [this]; exact MeasurableSet.univ

lemma fvg_ex_C_congr {a r t s : ℝ} (hr : 0 ≤ r) (hts : t ≤ s) {f g : fvx_E 2}
    (hfg : ∀ x ∈ Icc (0 : ℝ) s, fvx_ev two_pos x f = fvx_ev two_pos x g) :
    fvg_ex_C a r t f → fvg_ex_C a r t g := by
  rintro ⟨u, hu1, hu2, hc⟩
  refine ⟨u, hu1, hu2, fun x hx => ?_⟩
  have hru : r ≤ u := (le_max_right a r).trans hu1
  have e : ∀ y ∈ Icc (u - r) u, fvg_path g y = fvg_path f y := fun y hy =>
    (hfg y ⟨by linarith [hy.1], by linarith [hy.2]⟩).symm
  rw [e x hx, e u ⟨by linarith, le_rfl⟩]
  exact hc x hx

/-- The capped first time `max δ (min τ (2 - δ - h))`. -/
def fvg_ex_sig (a r δ h : ℝ) (f : fvx_E 2) : ℝ :=
  max δ (min (fvg_tau (fvg_path f) 2 a r) (2 - δ - h))

lemma fvg_ex_sig_stop {a r δ h : ℝ} (hr : 0 ≤ r) : fvg_IsStop (fvg_ex_sig a r δ h) := by
  refine ⟨measurable_const.max ((fvg_ex_tau_meas hr).min measurable_const), ?_⟩
  intro f g s hs hfg
  rcases lt_or_ge s 2 with hs2 | hs2
  · have key : ∀ t ≤ s, (fvg_ex_sig a r δ h f ≤ t ↔ fvg_ex_sig a r δ h g ≤ t) := by
      intro t hts
      have ht2 : t < 2 := hts.trans_lt hs2
      simp only [fvg_ex_sig, max_le_iff, min_le_iff, fvg_ex_tau_le_iff hr ht2]
      have h1 := fvg_ex_C_congr (a := a) hr hts hfg
      have h2 := fvg_ex_C_congr (a := a) hr hts (fun x hx => (hfg x hx).symm)
      tauto
    have hg : fvg_ex_sig a r δ h g ≤ s := (key s le_rfl).1 hs
    exact le_antisymm ((key _ hs).1 le_rfl) ((key _ hg).2 le_rfl)
  · have : f = g := by
      ext1 x
      have := hfg x.1 ⟨x.2.1, x.2.2.trans hs2⟩
      simpa [fvx_ev, projIcc_val] using this
    rw [this]

end FV
