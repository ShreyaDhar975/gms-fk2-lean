import GMSFK2.KQPos
import GMSFK2.BMLemmas

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real Metric
open scoped Classical ENNReal NNReal BoundedContinuousFunction


/-!
# Lemma `prop-last-conv`: joint convergence of `(Zⁿ, K_{n,m}^H/n, Q_{n,m}^H/√n)` given `I > n`

Paper (arXiv 1505.03375, §3.5): uniformly over `m ∈ [n^{1/2}/C, C n^{1/2}]`, the Prokhorov
distance between the conditional law of `(Zⁿ, n^{−1}K_{n,m}^H, n^{−1/2}Q_{n,m}^H)` given `{I > n}`
and the law of `(Ẑ, τ̂_{m/√n}, V̂(τ̂_{m/√n}))` is at most `ε` for `n ≥ n_*(ε, C)`.

## Main results
* `last_conv`: the lemma. It gives a law `M̂` on `PathT` (the meander) that is the weak limit of the
  conditional laws of `Zⁿ` given `I > n` (so `M̂` is uniquely determined), plus the uniform bound
  `levyProkhorovDist (lcLaw p n m) (M̂.map (lcPsi (m/√n))) ≤ ε`.
* `last_conv_of`: the same for any `M̂` satisfying that convergence and the no-atom property.
* `lc_uniform`: abstract form. If `Pₙ → M` in Lévy–Prokhorov and `M` has the no-atom property,
  then `d_LP(Pₙ ∘ Ψ_u⁻¹, M ∘ Ψ_u⁻¹) → 0` uniformly in `u ∈ [a, b]` with `a > 0`.
* `lc_triple_eq`: on `{I > n}`, `(Zⁿ, K/n, Q/√n) = Ψ_{m/√n}(Zⁿ)` **exactly**, because `Zⁿ` is
  the linear interpolation. The paper's rounding `o_n(1)` is not needed.
* `lcTau_eq_lastHit`: reconciliation with `BMLemmas.lastHit`.

## Conventions and deviations
* *Prokhorov distance*: Mathlib's `levyProkhorovDist` on `PathT × ℝ × ℝ`, with the sup metric on
  paths and the max metric on the product. As in GMS Theorem A.1 (`no_order_conv_ML`), the path
  `Zⁿ|_{[0,1]}` is represented in reversed time by `negHalf (refl Zⁿ) ∈ PathT`. This is
  isometric to the paper's `C([0,1], ℝ²)`. Forward time `s` is the point `−s`
  (`lcPt`, `lcU`, `lcV`).
* *`τ̂_u` convention* (`lcTau`): `τ̂_u` is the last `s ∈ [0,1]` with `Û(s) ≤ u` if `Û(1) > u`,
  and `0` if `Û(1) ≤ u`. This is the paper's definition ("`= 0` if no such `t` exists"), up to
  the null event `Û(1) = u`. It also matches the discrete convention exactly:
  `K_{n,m}^H = 0 = Q_{n,m}^H` iff `N_H(X(1,n)) ≤ m` (`lc_triple_eq`).
  - The project's `lastHit` returns `1` (not `0`) when `Û(1) ≤ u`; on `{Û(1) > u}` the two agree
    (`lcTau_eq_lastHit`).
  - PAPER SLIP: the proof asserts `{τ̂_u = 0} = {sup Û < u}`. With the paper's own definition this
    event is `{Û(1) < u}` (a.s.). So the needed input is that `Û(1)` has no atom at `u`, not that
    `sup Û` has none.
* *Route*: no Skorokhod coupling. Instead:
  - Mathlib's metrization of weak convergence by Lévy–Prokhorov
    (`LevyProkhorov.continuous_ofMeasure_probabilityMeasure`), applied on the separable space
    `PathT`;
  - a deterministic robustness lemma for `τ̂` (`lcTau_robust`; the paper's conditions 2–3);
  - open, measurable good sets (`lcGd`, `lcH`);
  - compactness in `u ∈ [1/C, C]`.

  The paper's uniform-in-`u` conditions 2 and 3 are *derived* from a pointwise a.s. fact
  (`lc_exists_good`) by this compactness argument. They are not imported.

## Imported premises
The premises of `no_order_conv_ML` (`Shimura43`, `Shimura2`, `BMSupport`, `MeanderUniform`,
`MinCDFCont`, `MeanderLimit`), `SheffieldCoupling` (only to supply Brownian motions), and one new
premise:
* **`Imported.MeanderMinNoAtom`**: for `u > 0` and `a ∈ (0,1]`, `P(min_{[a,1]} Û = u) = 0` under
  the meander law. This is a single standard fact: the Markov property and `h`-transform
  description of the meander (Shimura 1985; Garbit 2009), plus the absolutely continuous law of
  the Brownian minimum (Mörters–Peres).
-/

noncomputable section

namespace GMS
namespace FK2

open PS XA AO

/-! ### Forward-time coordinates and the last-exit functional -/

/-- The point `−s ∈ [−1, 1]` (projected): forward time `s` of the meander. -/
def lcPt (s : ℝ) : Set.Icc (-1 : ℝ) 1 := Set.projIcc (-1) 1 (by norm_num) (-s)

/-- `Û(s)`: the hamburger coordinate of `γ` at forward time `s`. -/
def lcU (γ : PathT) (s : ℝ) : ℝ := (γ (lcPt s)).1

/-- `V̂(s)`: the cheeseburger coordinate of `γ` at forward time `s`. -/
def lcV (γ : PathT) (s : ℝ) : ℝ := (γ (lcPt s)).2

/-- `{0} ∪ {s ∈ [0,1] : Û(s) ≤ u}`. -/
def lcS (u : ℝ) (γ : PathT) : Set ℝ := insert 0 {s | s ∈ Icc (0 : ℝ) 1 ∧ lcU γ s ≤ u}

/-- `τ̂_u`: the last time `s ∈ [0,1]` with `Û(s) ≤ u` if `Û(1) > u`, and `0` otherwise. -/
def lcTau (u : ℝ) (γ : PathT) : ℝ := if u < lcU γ 1 then sSup (lcS u γ) else 0

/-- `γ ↦ (γ, τ̂_u, V̂(τ̂_u))`. -/
def lcPsi (u : ℝ) (γ : PathT) : PathT × ℝ × ℝ := (γ, lcTau u γ, lcV γ (lcTau u γ))

lemma continuous_lcPt : Continuous lcPt := continuous_projIcc.comp continuous_neg

lemma coe_lcPt {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ((lcPt s : Set.Icc (-1 : ℝ) 1) : ℝ) = -s := by
  unfold lcPt; rw [Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]

lemma lcPt_neg (t : Set.Icc (-1 : ℝ) 1) : lcPt (-(t : ℝ)) = t := by
  unfold lcPt; rw [neg_neg]; exact Set.projIcc_val _ t

lemma continuous_lcU (γ : PathT) : Continuous (lcU γ) :=
  continuous_fst.comp (γ.continuous.comp continuous_lcPt)

lemma continuous_lcV2 : Continuous fun q : PathT × ℝ => lcV q.1 q.2 :=
  continuous_snd.comp (continuous_eval.comp (continuous_fst.prodMk (continuous_lcPt.comp continuous_snd)))

lemma continuous_lcU2 : Continuous fun q : PathT × ℝ => lcU q.1 q.2 :=
  continuous_fst.comp (continuous_eval.comp (continuous_fst.prodMk (continuous_lcPt.comp continuous_snd)))

lemma lc_abs_fst_le (a b : ℝ × ℝ) : |a.1 - b.1| ≤ dist a b := by
  rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _

lemma lc_abs_snd_le (a b : ℝ × ℝ) : |a.2 - b.2| ≤ dist a b := by
  rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _

lemma lcU_close (γ γ' : PathT) (s : ℝ) : |lcU γ s - lcU γ' s| ≤ dist γ γ' :=
  (lc_abs_fst_le _ _).trans (ContinuousMap.dist_apply_le_dist _)

lemma lcV_close (γ γ' : PathT) (s : ℝ) : |lcV γ s - lcV γ' s| ≤ dist γ γ' :=
  (lc_abs_snd_le _ _).trans (ContinuousMap.dist_apply_le_dist _)

lemma lcS_sub (u : ℝ) (γ : PathT) : lcS u γ ⊆ Icc 0 1 := by
  intro s hs
  rcases hs with rfl | hs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hs.1

lemma lcS_bdd (u : ℝ) (γ : PathT) : BddAbove (lcS u γ) := ⟨1, fun _ hs => (lcS_sub u γ hs).2⟩

lemma lcS_ne (u : ℝ) (γ : PathT) : (lcS u γ).Nonempty := ⟨0, mem_insert _ _⟩

lemma lcS_closed (u : ℝ) (γ : PathT) : IsClosed (lcS u γ) := by
  unfold lcS
  rw [Set.insert_eq]
  exact isClosed_singleton.union (isClosed_Icc.inter (isClosed_le (continuous_lcU γ)
    continuous_const))

lemma lc_sSup_nonneg (u : ℝ) (γ : PathT) : 0 ≤ sSup (lcS u γ) :=
  le_csSup (lcS_bdd u γ) (mem_insert _ _)

lemma lc_sSup_le_one (u : ℝ) (γ : PathT) : sSup (lcS u γ) ≤ 1 :=
  csSup_le (lcS_ne u γ) fun _ hs => (lcS_sub u γ hs).2

lemma lcTau_nonneg (u : ℝ) (γ : PathT) : 0 ≤ lcTau u γ := by
  unfold lcTau; split_ifs
  · exact lc_sSup_nonneg u γ
  · exact le_rfl

lemma lcTau_le_one (u : ℝ) (γ : PathT) : lcTau u γ ≤ 1 := by
  unfold lcTau; split_ifs
  · exact lc_sSup_le_one u γ
  · exact zero_le_one

lemma lc_sSup_le_iff {u a : ℝ} (ha : 0 ≤ a) (γ : PathT) :
    sSup (lcS u γ) ≤ a ↔ ∀ s, a < s → s ≤ 1 → u < lcU γ s := by
  constructor
  · intro h s has hs1
    by_contra hc
    push Not at hc
    have : s ∈ lcS u γ := Or.inr ⟨⟨by linarith, hs1⟩, hc⟩
    have := le_csSup (lcS_bdd u γ) this
    linarith
  · intro h
    refine csSup_le (lcS_ne u γ) fun x hx => ?_
    rcases hx with rfl | ⟨⟨hx0, hx1⟩, hxu⟩
    · exact ha
    · by_contra hc
      push Not at hc
      have := h x hc hx1
      linarith

/-- `{γ : ∃ t ≤ c, (γ t).1 ≤ u}` is closed. -/
lemma lc_closed_exists (c u : ℝ) :
    IsClosed {γ : PathT | ∃ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ c ∧ (γ t).1 ≤ u} := by
  have hc : IsClosed {q : PathT × Set.Icc (-1 : ℝ) 1 | (q.2 : ℝ) ≤ c ∧ (q.1 q.2).1 ≤ u} :=
    (isClosed_le (continuous_subtype_val.comp continuous_snd :
        Continuous fun q : PathT × Set.Icc (-1 : ℝ) 1 => (q.2 : ℝ)) continuous_const).inter
      (isClosed_le (continuous_fst.comp continuous_eval :
        Continuous fun q : PathT × Set.Icc (-1 : ℝ) 1 => (q.1 q.2).1) continuous_const)
  have := isClosedMap_fst_of_compactSpace _ hc
  convert this using 1
  ext γ
  simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]

lemma measurable_lc_sSup (u : ℝ) : Measurable fun γ : PathT => sSup (lcS u γ) := by
  refine measurable_of_Iic fun a => ?_
  by_cases ha : 0 ≤ a
  · have e : (fun γ : PathT => sSup (lcS u γ)) ⁻¹' Iic a =
        (⋃ k : ℕ, {γ : PathT | ∃ t : Set.Icc (-1 : ℝ) 1,
          (t : ℝ) ≤ -a - 1 / ((k : ℝ) + 1) ∧ (γ t).1 ≤ u})ᶜ := by
      ext γ
      simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists,
        not_and, not_le]
      rw [lc_sSup_le_iff ha]
      constructor
      · intro h k t ht
        have h1 := h (-(t : ℝ)) (by
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith) (by linarith [t.2.1])
        rwa [lcU, lcPt_neg] at h1
      · intro h s has hs1
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < s - a by linarith)
        have := h k (lcPt s) (by rw [coe_lcPt (by linarith) hs1]; linarith)
        exact this
    rw [e]
    exact (MeasurableSet.iUnion fun k => (lc_closed_exists _ _).measurableSet).compl
  · have e : (fun γ : PathT => sSup (lcS u γ)) ⁻¹' Iic a = ∅ := by
      ext γ
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      linarith [lc_sSup_nonneg u γ]
    rw [e]; exact MeasurableSet.empty

lemma measurable_lcTau (u : ℝ) : Measurable (lcTau u) := by
  have hs : MeasurableSet {γ : PathT | u < lcU γ 1} :=
    (isOpen_lt continuous_const (continuous_lcU2.comp
      (continuous_id.prodMk continuous_const))).measurableSet
  exact Measurable.ite hs (measurable_lc_sSup u) measurable_const

lemma measurable_lcPsi (u : ℝ) : Measurable (lcPsi u) := by
  refine measurable_id.prodMk ((measurable_lcTau u).prodMk ?_)
  exact continuous_lcV2.measurable.comp (measurable_id.prodMk (measurable_lcTau u))


/-! ### Robust continuity of `τ̂_u` -/

/-- The quantitative good event at level `u` (scales `δ₁`, `η`): either `Û(1) < u − η`, or
`Û(1) > u + η`, `Û ≥ u + η` on `[τ̂_u + δ₁, 1]`, and (unless `τ̂_u ≤ δ₁`) `Û ≤ u − η` somewhere in
`[τ̂_u − δ₁, τ̂_u]`. These are the paper's conditions 2–3 in the proof of `prop-last-conv`. -/
def lcGood (γ : PathT) (u δ₁ η : ℝ) : Prop :=
  lcU γ 1 < u - η ∨ (u + η < lcU γ 1 ∧
    (∀ s, lcTau u γ + δ₁ ≤ s → s ≤ 1 → u + η ≤ lcU γ s) ∧
    (lcTau u γ ≤ δ₁ ∨ ∃ s, lcTau u γ - δ₁ ≤ s ∧ s ≤ lcTau u γ ∧ 0 ≤ s ∧ lcU γ s ≤ u - η))

lemma lcGood_mono {γ : PathT} {u δ₁ η η' : ℝ} (h : lcGood γ u δ₁ η) (hη : η' ≤ η) :
    lcGood γ u δ₁ η' := by
  rcases h with h | ⟨h1, h2, h3⟩
  · left; linarith
  · right
    refine ⟨by linarith, fun s a b => le_trans (by linarith) (h2 s a b), ?_⟩
    rcases h3 with h3 | ⟨s, a, b, c, d⟩
    · exact Or.inl h3
    · exact Or.inr ⟨s, a, b, c, by linarith⟩

lemma lcTau_of_lt {u : ℝ} {γ : PathT} (h : u < lcU γ 1) : lcTau u γ = sSup (lcS u γ) := by
  unfold lcTau; simp only [h, ↓reduceIte]

lemma lcTau_of_le {u : ℝ} {γ : PathT} (h : lcU γ 1 ≤ u) : lcTau u γ = 0 := by
  unfold lcTau; simp only [not_lt.2 h, ↓reduceIte]

/-- **Robustness of `τ̂`**: on the good event for `(g, u)`, every path `γ` within `η/4` of `g`
and every level `u'` within `η/4` of `u` have `|τ̂_{u'}(γ) − τ̂_u(g)| ≤ δ₁`. -/
lemma lcTau_robust {g γ : PathT} {u u' δ₁ η : ℝ} (hg : lcGood g u δ₁ η) (hδ : 0 < δ₁)
    (hu : |u' - u| ≤ η / 4) (hd : dist g γ < η / 4) : |lcTau u' γ - lcTau u g| ≤ δ₁ := by
  have hU : ∀ s, |lcU g s - lcU γ s| < η / 4 := fun s => (lcU_close g γ s).trans_lt hd
  have hu1 := (abs_le.1 hu).1
  have hu2 := (abs_le.1 hu).2
  rcases hg with h | ⟨h1, h2, h3⟩
  · have e1 := (abs_lt.1 (hU 1)).1
    rw [lcTau_of_le (show lcU g 1 ≤ u by linarith), lcTau_of_le (show lcU γ 1 ≤ u' by linarith),
      sub_zero, abs_zero]
    exact hδ.le
  · have e1 := (abs_lt.1 (hU 1)).2
    set τg := lcTau u g
    have hτg0 : 0 ≤ τg := lcTau_nonneg u g
    have hτg1 : τg ≤ 1 := lcTau_le_one u g
    rw [lcTau_of_lt (show u' < lcU γ 1 by linarith)]
    have hup : sSup (lcS u' γ) ≤ τg + δ₁ := by
      rw [lc_sSup_le_iff (by linarith)]
      intro s hs hs1
      have := h2 s hs.le hs1
      have := (abs_lt.1 (hU s)).2
      linarith
    have hlow : τg - δ₁ ≤ sSup (lcS u' γ) := by
      rcases h3 with h3 | ⟨s, hs1, hs2, hs0, hsu⟩
      · linarith [lc_sSup_nonneg u' γ]
      · have := (abs_lt.1 (hU s)).1
        have hmem : s ∈ lcS u' γ := Or.inr ⟨⟨hs0, by linarith⟩, by linarith⟩
        exact hs1.trans (le_csSup (lcS_bdd u' γ) hmem)
    rw [abs_le]; constructor <;> linarith

/-- **Pointwise goodness.** If `Û` has no minimum exactly at level `u` on any `[a, 1]` with
rational `a ∈ (0, 1]`, then for every `δ₁ > 0` some `η > 0` makes the good event hold. -/
lemma lc_exists_good {γ : PathT} {u δ₁ : ℝ} (hδ : 0 < δ₁)
    (hγ : ∀ a : ℚ, 0 < (a : ℝ) → (a : ℝ) ≤ 1 →
      ¬ ((∀ s, (a : ℝ) ≤ s → s ≤ 1 → u ≤ lcU γ s) ∧ ∃ s, (a : ℝ) ≤ s ∧ s ≤ 1 ∧ lcU γ s = u)) :
    ∃ η, 0 < η ∧ lcGood γ u δ₁ η := by
  rcases lt_trichotomy (lcU γ 1) u with h | h | h
  · exact ⟨(u - lcU γ 1) / 2, by linarith, Or.inl (by linarith)⟩
  · exfalso
    refine hγ 1 (by norm_num) (by norm_num) ⟨fun s h1 h2 => ?_, ⟨1, by norm_num, le_rfl, h⟩⟩
    have : s = 1 := le_antisymm h2 (by exact_mod_cast h1)
    rw [this, h]
  · set τ := lcTau u γ with hτdef
    have hτ : τ = sSup (lcS u γ) := lcTau_of_lt h
    have hτ0 : 0 ≤ τ := lcTau_nonneg u γ
    have hτ1 : τ ≤ 1 := lcTau_le_one u γ
    have hτS : τ ∈ lcS u γ := by
      rw [hτ]; exact (lcS_closed u γ).csSup_mem (lcS_ne u γ) (lcS_bdd u γ)
    have hafter : ∀ s, τ < s → s ≤ 1 → u < lcU γ s :=
      (lc_sSup_le_iff hτ0 γ).1 hτ.symm.le
    obtain ⟨η₁, hη₁, hm⟩ : ∃ η₁, 0 < η₁ ∧ ∀ s, τ + δ₁ ≤ s → s ≤ 1 → u + η₁ ≤ lcU γ s := by
      by_cases hK : τ + δ₁ ≤ 1
      · obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hK)
          (continuous_lcU γ).continuousOn
        have := hafter s₀ (by linarith [hs₀.1]) hs₀.2
        refine ⟨lcU γ s₀ - u, by linarith, fun s hs1 hs2 => ?_⟩
        have := hmin ⟨hs1, hs2⟩
        simp only [mem_ofPred_eq] at this
        linarith
      · exact ⟨1, one_pos, fun s hs1 hs2 => absurd (hs1.trans hs2) hK⟩
    obtain ⟨η₂, hη₂, hdip⟩ : ∃ η₂, 0 < η₂ ∧ (τ ≤ δ₁ ∨
        ∃ s, τ - δ₁ ≤ s ∧ s ≤ τ ∧ 0 ≤ s ∧ lcU γ s ≤ u - η₂) := by
      by_cases hτδ : τ ≤ δ₁
      · exact ⟨1, one_pos, Or.inl hτδ⟩
      by_cases hex : ∃ s, τ - δ₁ ≤ s ∧ s ≤ τ ∧ 0 ≤ s ∧ lcU γ s < u
      · obtain ⟨s, h1, h2, h3, h4⟩ := hex
        exact ⟨u - lcU γ s, by linarith, Or.inr ⟨s, h1, h2, h3, by linarith⟩⟩
      exfalso
      push Not at hτδ hex
      have hτpos : 0 < τ := by linarith
      have hUτ : lcU γ τ ≤ u := by
        rcases hτS with h0 | ⟨-, h1⟩
        · exact absurd h0 hτpos.ne'
        · exact h1
      have hUτ' : lcU γ τ = u := le_antisymm hUτ (hex τ (by linarith) le_rfl hτ0)
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show τ - δ₁ < τ by linarith)
      refine hγ a (by linarith) (by linarith) ⟨fun s hs1 hs2 => ?_, ⟨τ, ha2.le, hτ1, hUτ'⟩⟩
      by_cases hsτ : s ≤ τ
      · exact hex s (by linarith) hsτ (by linarith)
      · exact (hafter s (lt_of_not_ge hsτ) hs2).le
    refine ⟨min (min η₁ η₂) ((lcU γ 1 - u) / 2), lt_min (lt_min hη₁ hη₂) (by linarith),
      Or.inr ⟨?_, fun s hs1 hs2 => ?_, ?_⟩⟩
    · linarith [min_le_right (min η₁ η₂) ((lcU γ 1 - u) / 2)]
    · linarith [hm s hs1 hs2, min_le_left (min η₁ η₂) ((lcU γ 1 - u) / 2), min_le_left η₁ η₂]
    · rcases hdip with h1 | ⟨s, h1, h2, h3, h4⟩
      · exact Or.inl h1
      · refine Or.inr ⟨s, h1, h2, h3, ?_⟩
        linarith [min_le_left (min η₁ η₂) ((lcU γ 1 - u) / 2), min_le_right η₁ η₂]


/-! ### Prokhorov closeness of images -/

/-- **Prokhorov closeness of images.** If `d_LP(M, P) < δ' ≤ δ` and, outside an `M`-small set,
`Ψ` maps the `δ`-ball around `x` into the `ε₀`-ball around `Ψ x`, then
`d_LP(P ∘ Ψ⁻¹, M ∘ Ψ⁻¹) ≤ max ε₀ (δ' + η)`. (This replaces the Skorokhod coupling of the paper.) -/
lemma lc_LP_map {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    (M P : Measure E) [IsProbabilityMeasure M] [IsProbabilityMeasure P] {Ψ : E → F}
    (hΨ : Measurable Ψ) {ε₀ δ δ' η : ℝ} (hδ' : 0 ≤ δ') (hδδ : δ' ≤ δ) (hε₀ : 0 ≤ ε₀)
    (hη : 0 ≤ η) (hLP : levyProkhorovEDist M P < ENNReal.ofReal δ')
    (hG : M {x | ¬ ∀ y, dist x y < δ → dist (Ψ x) (Ψ y) < ε₀} ≤ ENNReal.ofReal η) :
    levyProkhorovDist (P.map Ψ) (M.map Ψ) ≤ max ε₀ (δ' + η) := by
  rw [levyProkhorovDist_comm]
  refine levyProkhorovDist_le_of_forall_le _ _ (le_max_of_le_left hε₀) fun ε' B hε' hB => ?_
  set G := {x | ∀ y, dist x y < δ → dist (Ψ x) (Ψ y) < ε₀}
  set A := Ψ ⁻¹' B ∩ G
  have h1 : M (Ψ ⁻¹' B) ≤ M A + M Gᶜ := by
    refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
    by_cases h : x ∈ G
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have h2 : M A ≤ P (thickening δ' A) + ENNReal.ofReal δ' := by
    have := left_measure_le_of_levyProkhorovEDist_lt hLP (B := closure A)
      isClosed_closure.measurableSet
    rw [ENNReal.toReal_ofReal hδ', thickening_closure] at this
    exact (measure_mono subset_closure).trans this
  have h3 : thickening δ' A ⊆ Ψ ⁻¹' thickening ε' B := by
    intro x hx
    rw [mem_thickening_iff] at hx
    obtain ⟨a, ⟨haB, haG⟩, hax⟩ := hx
    have := haG x (by rw [dist_comm]; linarith)
    rw [mem_preimage, mem_thickening_iff]
    exact ⟨Ψ a, haB, by rw [dist_comm]; linarith [le_max_left ε₀ (δ' + η)]⟩
  rw [Measure.map_apply hΨ hB, Measure.map_apply hΨ isOpen_thickening.measurableSet]
  calc M (Ψ ⁻¹' B) ≤ P (thickening δ' A) + ENNReal.ofReal δ' + ENNReal.ofReal η :=
        h1.trans (add_le_add h2 hG)
    _ ≤ P (Ψ ⁻¹' thickening ε' B) + ENNReal.ofReal ε' := by
        rw [add_assoc, ← ENNReal.ofReal_add hδ' hη]
        exact add_le_add (measure_mono h3)
          (ENNReal.ofReal_le_ofReal (by linarith [le_max_right ε₀ (δ' + η)]))

/-! ### Uniform Prokhorov bound for the last-exit functional -/

/-- The modulus-of-continuity event for `V̂`. -/
def lcW (r κ : ℝ) : Set PathT := {γ | ∀ s s' : ℝ, |s - s'| ≤ r → |lcV γ s - lcV γ s'| ≤ κ}

lemma lcW_closed (r κ : ℝ) : IsClosed (lcW r κ) := by
  have : lcW r κ = ⋂ s : ℝ, ⋂ s' : ℝ, {γ | |s - s'| ≤ r → |lcV γ s - lcV γ s'| ≤ κ} := by
    ext γ; simp [lcW]
  rw [this]
  refine isClosed_iInter fun s => isClosed_iInter fun s' => ?_
  by_cases h : |s - s'| ≤ r
  · simp only [h, true_implies]
    refine isClosed_le ?_ continuous_const
    exact ((continuous_lcV2.comp (continuous_id.prodMk continuous_const)).sub
      (continuous_lcV2.comp (continuous_id.prodMk continuous_const))).abs
  · simp only [h, false_implies, ofPred_true, isClosed_univ]

lemma lc_uc_V (γ : PathT) : UniformContinuous (lcV γ) := by
  have h1 : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
  have h2 : UniformContinuous lcPt :=
    (LipschitzWith.projIcc (show (-1 : ℝ) ≤ 1 by norm_num)).uniformContinuous.comp
      _root_.uniformContinuous_neg
  exact uniformContinuous_snd.comp (h1.comp h2)

lemma lc_exists_W (M : Measure PathT) [IsProbabilityMeasure M] {κ θ : ℝ} (hκ : 0 < κ)
    (hθ : 0 < θ) : ∃ r : ℝ, 0 < r ∧ M (lcW r κ)ᶜ < ENNReal.ofReal θ := by
  set W : ℕ → Set PathT := fun k => lcW (1 / ((k : ℝ) + 1)) κ
  have hmono : Monotone W := by
    intro i j hij γ hγ s s' hs
    refine hγ s s' (hs.trans ?_)
    have : (i : ℝ) + 1 ≤ j + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    exact one_div_le_one_div_of_le (by positivity) this
  have hU : (⋃ k, W k) = univ := by
    refine eq_univ_of_forall fun γ => ?_
    obtain ⟨d, hd, hdd⟩ := Metric.uniformContinuous_iff.1 (lc_uc_V γ) κ hκ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd
    refine mem_iUnion.2 ⟨k, fun s s' hs => ?_⟩
    have := hdd (a := s) (b := s') (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this; exact this.le
  have ht := tendsto_measure_iInter_atTop (μ := M) (s := fun k => (W k)ᶜ)
    (fun k => (lcW_closed _ _).measurableSet.compl.nullMeasurableSet)
    (fun i j hij => compl_subset_compl.2 (hmono hij)) ⟨0, measure_ne_top _ _⟩
  rw [← compl_iUnion, hU, compl_univ, measure_empty] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal θ by
    simpa using hθ))).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩


/-- The level event `{Û ≥ u on [a, 1], with equality somewhere}`: `min_{[a,1]} Û = u`. -/
def lcLevEv (u a : ℝ) : Set PathT :=
  {γ | (∀ s, a ≤ s → s ≤ 1 → u ≤ lcU γ s) ∧ ∃ s, a ≤ s ∧ s ≤ 1 ∧ lcU γ s = u}

/-- An open thickening of the good event at scale `η = 1/(k+1)`. -/
def lcGd (u δ₁ : ℝ) (k : ℕ) : Set PathT :=
  thickening (1 / ((k : ℝ) + 1) / 8) {g | lcGood g u δ₁ (1 / ((k : ℝ) + 1))}

/-- `⋂_{j ≥ k} lcGd u δ₁ j` (measurable, increasing in `k`). -/
def lcH (u δ₁ : ℝ) (k : ℕ) : Set PathT := ⋂ j, ⋂ (_ : k ≤ j), lcGd u δ₁ j

lemma lcH_meas (u δ₁ : ℝ) (k : ℕ) : MeasurableSet (lcH u δ₁ k) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => isOpen_thickening.measurableSet

lemma lcH_mono (u δ₁ : ℝ) : Monotone (lcH u δ₁) := fun i j hij γ hγ => by
  simp only [lcH, mem_iInter] at hγ ⊢
  exact fun l hl => hγ l (hij.trans hl)

lemma lc_exists_H (M : Measure PathT) [IsProbabilityMeasure M] {u δ₁ θ : ℝ} (hδ : 0 < δ₁)
    (hθ : 0 < θ) (hlev : ∀ a : ℚ, 0 < (a : ℝ) → (a : ℝ) ≤ 1 → M (lcLevEv u a) = 0) :
    ∃ k : ℕ, M (lcH u δ₁ k)ᶜ < ENNReal.ofReal θ := by
  have hae : ∀ᵐ γ ∂M, ∀ a : ℚ, 0 < (a : ℝ) → (a : ℝ) ≤ 1 → γ ∉ lcLevEv u a := by
    rw [ae_all_iff]; intro a
    by_cases ha : 0 < (a : ℝ) ∧ (a : ℝ) ≤ 1
    · have h0 := hlev a ha.1 ha.2
      have : ∀ᵐ γ ∂M, γ ∉ lcLevEv u a := by
        rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using h0
      filter_upwards [this] with γ hγ _ _ using hγ
    · exact Eventually.of_forall fun γ h1 h2 => absurd ⟨h1, h2⟩ ha
  have hnull : M (⋂ k, (lcH u δ₁ k)ᶜ) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae)
    intro γ hγ hgood
    simp only [mem_iInter, mem_compl_iff] at hγ
    obtain ⟨η, hη, hg⟩ := lc_exists_good hδ (fun a h1 h2 h => hgood a h1 h2 h)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
    apply hγ k
    simp only [lcH, mem_iInter]
    intro j hj
    have hjη : 1 / ((j : ℝ) + 1) ≤ η := by
      refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hk.le
      exact_mod_cast Nat.add_le_add_right hj 1
    exact self_subset_thickening (by positivity) _ (lcGood_mono hg hjη)
  have ht := tendsto_measure_iInter_atTop (μ := M) (s := fun k => (lcH u δ₁ k)ᶜ)
    (fun k => (lcH_meas u δ₁ k).compl.nullMeasurableSet)
    (fun i j hij => compl_subset_compl.2 (lcH_mono u δ₁ hij)) ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  exact (ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal θ by
    simpa using hθ))).exists

/-- **Uniform Prokhorov bound for the last-exit functional.** If `P n → M` in the
Lévy–Prokhorov metric and `M` gives no mass to the level events `lcLevEv u a` (`u > 0`,
`a ∈ (0,1] ∩ ℚ`), then `d_LP(P n ∘ Ψ_u⁻¹, M ∘ Ψ_u⁻¹) → 0` uniformly in `u ∈ [a, b]`, `a > 0`,
where `Ψ_u(γ) = (γ, τ̂_u, V̂(τ̂_u))`. -/
theorem lc_uniform (M : Measure PathT) [IsProbabilityMeasure M] (P : ℕ → Measure PathT)
    [∀ n, IsProbabilityMeasure (P n)]
    (hP : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, levyProkhorovEDist M (P n) < ENNReal.ofReal δ)
    (hlev : ∀ u : ℝ, 0 < u → ∀ a : ℚ, 0 < (a : ℝ) → (a : ℝ) ≤ 1 → M (lcLevEv u a) = 0)
    {a b : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ Icc a b,
      levyProkhorovDist ((P n).map (lcPsi u)) (M.map (lcPsi u)) ≤ ε := by
  obtain ⟨r, hr, hW⟩ := lc_exists_W M (κ := ε / 8) (θ := ε / 8) (by positivity) (by positivity)
  set δ₁ := min (r / 2) (ε / 8) with hδ₁def
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hk : ∀ u ∈ Icc a b, ∃ k : ℕ, M (lcH u δ₁ k)ᶜ < ENNReal.ofReal (ε / 8) :=
    fun u hu => lc_exists_H M hδ₁ (by positivity) (hlev u (by linarith [hu.1]))
  choose k hk using hk
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_nhds_subcover'
    (fun u hu => ball u (1 / ((k u hu : ℝ) + 1) / 8)) (fun u hu => ball_mem_nhds u (by positivity))
  set K : ℕ := t.sup (fun x => k x.1 x.2)
  set δ := min (1 / ((K : ℝ) + 1) / 8) (ε / 8) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [hP δ hδ] with n hn u hu
  have hmem := ht hu
  simp only [mem_iUnion] at hmem
  obtain ⟨x, hxt, hux⟩ := hmem
  set kx := k x.1 x.2 with hkx
  set η := 1 / ((kx : ℝ) + 1) with hηdef
  have hη : 0 < η := by positivity
  have hKx : kx ≤ K := Finset.le_sup (f := fun x => k x.1 x.2) hxt
  have hδη : δ ≤ η / 8 := by
    refine (min_le_left _ _).trans ?_
    have : (kx : ℝ) + 1 ≤ K + 1 := by exact_mod_cast Nat.add_le_add_right hKx 1
    have := one_div_le_one_div_of_le (by positivity) this
    linarith
  have hux' : |u - x.1| ≤ η / 4 := by
    rw [mem_ball, Real.dist_eq] at hux
    linarith
  have hG : M {γ | ¬ ∀ γ', dist γ γ' < δ → dist (lcPsi u γ) (lcPsi u γ') < ε / 2} ≤
      ENNReal.ofReal (ε / 4) := by
    have hsub : {γ | ¬ ∀ γ', dist γ γ' < δ → dist (lcPsi u γ) (lcPsi u γ') < ε / 2} ⊆
        (lcH x.1 δ₁ kx)ᶜ ∪ (lcW r (ε / 8))ᶜ := by
      intro γ hγ
      by_contra hc
      apply hγ
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hc
      obtain ⟨hH, hWγ⟩ := hc
      intro γ' hd
      have hgd : γ ∈ lcGd x.1 δ₁ kx := by
        simp only [lcH, mem_iInter] at hH; exact hH kx le_rfl
      obtain ⟨g, hg, hγg⟩ := mem_thickening_iff.1 hgd
      have hγg' : dist g γ < η / 8 := by rw [dist_comm]; exact hγg
      have h1 := lcTau_robust hg hδ₁ hux' (show dist g γ < η / 4 by linarith)
      have h2 := lcTau_robust hg hδ₁ hux'
        (show dist g γ' < η / 4 by linarith [dist_triangle g γ γ'])
      have hττ : |lcTau u γ - lcTau u γ'| ≤ 2 * δ₁ := by
        rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
      have hV1 := hWγ (lcTau u γ) (lcTau u γ') (by linarith [min_le_left (r / 2) (ε / 8)])
      have hV2 := lcV_close γ γ' (lcTau u γ')
      simp only [lcPsi, Prod.dist_eq, Real.dist_eq]
      have hτε : 2 * δ₁ ≤ ε / 4 := by linarith [min_le_right (r / 2) (ε / 8)]
      have hδε : δ ≤ ε / 8 := min_le_right _ _
      have hV : |lcV γ (lcTau u γ) - lcV γ' (lcTau u γ')| < ε / 2 := by
        have := abs_sub_le (lcV γ (lcTau u γ)) (lcV γ (lcTau u γ')) (lcV γ' (lcTau u γ'))
        linarith
      exact max_lt (by linarith) (max_lt (by linarith) hV)
    calc M _ ≤ M ((lcH x.1 δ₁ kx)ᶜ ∪ (lcW r (ε / 8))ᶜ) := measure_mono hsub
      _ ≤ M (lcH x.1 δ₁ kx)ᶜ + M (lcW r (ε / 8))ᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) := add_le_add (hk x.1 x.2).le hW.le
      _ ≤ ENNReal.ofReal (ε / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  have := lc_LP_map M (P n) (measurable_lcPsi u) hδ.le le_rfl (ε₀ := ε / 2) (by positivity)
    (η := ε / 4) (by positivity) hn hG
  refine this.trans (max_le (by linarith) ?_)
  linarith [min_le_right (1 / ((K : ℝ) + 1) / 8) (ε / 8)]


/-! ### The conditional laws of the rescaled path -/

/-- The conditional law of the path `negHalf (refl Zⁿ)` (the path `Zⁿ|_{[0,1]}` in reversed time)
given `I > n`. -/
def lcCondPath (p : unitInterval) (n : ℕ) : Measure PathT :=
  ((mu p)[|Igt n]).map (fun X => negHalf (refl (ZnPath n X 1)))

instance lcCond_prob (p : unitInterval) (n : ℕ) : IsProbabilityMeasure ((mu p)[|Igt n]) :=
  cond_isProbabilityMeasure (kq_Igt_pos p n).ne'

instance lcCondPath_prob (p : unitInterval) (n : ℕ) : IsProbabilityMeasure (lcCondPath p n) := by
  unfold lcCondPath; infer_instance

lemma lc_integral_cond (p : unitInterval) (n : ℕ) (F : PathT →ᵇ ℝ) :
    ∫ γ, F γ ∂(lcCondPath p n) = (∫ X in {X | (window X 1 n).orders = []},
      F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) / (mu p {X | (window X 1 n).orders = []}).toReal := by
  rw [lcCondPath, integral_map (measurable_negZnR n).aemeasurable
    F.continuous.aestronglyMeasurable, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul, Igt_eq]
  rfl

/-- `lcCondPath` as a `ProbabilityMeasure`. -/
def lcPM (p : unitInterval) (n : ℕ) : ProbabilityMeasure PathT := ⟨lcCondPath p n, inferInstance⟩

/-- A probability measure on paths as a `ProbabilityMeasure`. -/
def lcPM' (M : Measure PathT) [IsProbabilityMeasure M] : ProbabilityMeasure PathT :=
  ⟨M, inferInstance⟩

variable {p : unitInterval}

lemma lc_tendsto_weak {Mhat : Measure PathT} [IsProbabilityMeasure Mhat]
    (hconv : ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F →
      Tendsto (fun n : ℕ => (∫ X in {X | (window X 1 n).orders = []},
          F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) /
          (mu p {X | (window X 1 n).orders = []}).toReal)
        atTop (𝓝 (∫ γ, F γ ∂Mhat))) :
    Tendsto (lcPM p) atTop (𝓝 (lcPM' Mhat)) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  set c : ℝ := 1 / ((L : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcL : c * L ≤ 1 := by
    rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  let F : PathT →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => c * f x, continuous_const.mul hL.continuous⟩ (c * C) (fun x y => by
      show dist (c * f x) (c * f y) ≤ c * C
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc0]
      have := hC x y
      rw [Real.dist_eq] at this
      exact mul_le_mul_of_nonneg_left this hc0.le)
  have hF : ∀ x, F x = c * f x := fun x => rfl
  have hF1 : LipschitzWith 1 F := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [hF, hF, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc0, NNReal.coe_one, one_mul,
      ← Real.dist_eq]
    have := hL.dist_le_mul x y
    calc c * dist (f x) (f y) ≤ c * (L * dist x y) := mul_le_mul_of_nonneg_left this hc0.le
      _ = (c * L) * dist x y := by ring
      _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right hcL dist_nonneg
      _ = dist x y := one_mul _
  have h := hconv F hF1
  simp_rw [← lc_integral_cond] at h
  have e : ∀ μ : Measure PathT, ∫ γ, F γ ∂μ = c * ∫ γ, f γ ∂μ := fun μ => by
    simp only [hF]; exact integral_const_mul c f
  simp_rw [e] at h
  have h2 := h.const_mul c⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul] at h2
  exact h2

lemma lc_LP_tendsto {Mhat : Measure PathT} [IsProbabilityMeasure Mhat]
    (hconv : ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F →
      Tendsto (fun n : ℕ => (∫ X in {X | (window X 1 n).orders = []},
          F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) /
          (mu p {X | (window X 1 n).orders = []}).toReal)
        atTop (𝓝 (∫ γ, F γ ∂Mhat))) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      levyProkhorovEDist Mhat (lcCondPath p n) < ENNReal.ofReal δ := by
  intro δ hδ
  have h := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto _).comp
    (lc_tendsto_weak hconv)
  rw [Metric.tendsto_nhds] at h
  filter_upwards [h δ hδ] with n hn
  rw [Function.comp_apply, LevyProkhorov.dist_probabilityMeasure_def] at hn
  change levyProkhorovDist (lcCondPath p n) Mhat < δ at hn
  rw [levyProkhorovDist_comm] at hn
  rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top Mhat (lcCondPath p n))]
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 hn


/-! ### The discrete quantities are the functional applied to `Zⁿ` -/

lemma lc_linInterp_gt {a : ℤ → ℝ × ℝ} {c : ℝ} {k1 k2 : ℤ}
    (h : ∀ k : ℤ, k1 ≤ k → k ≤ k2 → c ≤ (a k).1) (h' : ∀ k : ℤ, k1 < k → k ≤ k2 → c < (a k).1)
    {x : ℝ} (hx1 : (k1 : ℝ) < x) (hx2 : x ≤ k2) : c < (linInterp a x).1 := by
  have hf1 : k1 ≤ ⌊x⌋ := Int.le_floor.2 hx1.le
  have hf2 : ⌊x⌋ ≤ k2 := Int.floor_le_iff.2 (by exact_mod_cast (show x < (k2 : ℝ) + 1 by linarith))
  unfold linInterp
  rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul]
  have hfr0 := Int.fract_nonneg x
  have hfr1 := Int.fract_lt_one x
  have hfl := Int.floor_add_fract x
  rcases eq_or_lt_of_le hfr0 with h0 | hpos
  · rw [← h0]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    have e : (⌊x⌋ : ℝ) = x := by linarith
    refine h' _ ?_ hf2
    exact_mod_cast (show (k1 : ℝ) < ⌊x⌋ by linarith)
  · have hlt : ⌊x⌋ + 1 ≤ k2 := by
      have : (⌊x⌋ : ℝ) < k2 := by linarith
      have : ⌊x⌋ < k2 := by exact_mod_cast this
      omega
    have e1 := h _ hf1 hf2
    have e2 := h' (⌊x⌋ + 1) (by omega) hlt
    have p1 := mul_pos hpos (sub_pos.2 e2)
    have p2 := mul_nonneg (sub_nonneg.2 hfr1.le) (sub_nonneg.2 e1)
    nlinarith

section Discrete

variable {n : ℕ} {X : Seq}

lemma lc_lattice (hn : 1 ≤ n) (hX : ∀ k, Y X k ≠ .flex) (hI : X ∈ Igt n) {j : ℕ} (hj : j ≤ n) :
    lcU (negHalf (refl (ZnPath n X 1))) ((j : ℝ) / n) = cB (window X 1 j) .H / √(n : ℝ) ∧
    lcV (negHalf (refl (ZnPath n X 1))) ((j : ℝ) / n) = cB (window X 1 j) .C / √(n : ℝ) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 := kq_count_eq hn hX hI hj .H
  have h2 := kq_count_eq hn hX hI hj .C
  constructor
  · rw [eq_div_iff hs.ne', h1, mul_comm]; rfl
  · rw [eq_div_iff hs.ne', h2, mul_comm]; rfl

lemma lc_interp (hn : 1 ≤ n) (hX : ∀ k, Y X k ≠ .flex) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    lcU (negHalf (refl (ZnPath n X 1))) x = (√(n : ℝ))⁻¹ * (linInterp (Dint X) (n * x)).1 := by
  unfold lcU
  rw [negHalf_apply, refl_apply, ZnPath_apply n hn X hX 1, Prod.smul_fst, smul_eq_mul]
  congr 4
  show (-(rhoN (lcPt x) : ℝ)) = x
  rw [coe_rhoN, coe_lcPt hx0 hx1, min_eq_left (by linarith), neg_neg]

lemma lc_dint (hn : 1 ≤ n) (hX : ∀ k, Y X k ≠ .flex) (hI : X ∈ Igt n) {j : ℕ} (hj : j ≤ n) :
    (Dint X (j : ℤ)).1 = cB (window X 1 j) .H := by
  have e1 := KR.crd_Dint X .H (j : ℤ)
  have e2 := Dm_boundsO hX .H j (noOrd_mono X hj (hI n hn le_rfl))
  rw [← e2, ← e1]; rfl

/-- **The discrete triple is `Ψ_u(Zⁿ)`.** On `{I > n}` (off the null set where some `F` is
unmatched), for `m ≥ 1` and `u = m/√n`:
`(Zⁿ, K_{n,m}^H/n, Q_{n,m}^H/√n) = (Zⁿ, τ̂_u(Zⁿ), V̂ⁿ(τ̂_u(Zⁿ)))` exactly. When
`N_H(X(1,n)) ≤ m`, both sides have `K = 0`, `τ̂_u = 0`. -/
lemma lc_triple_eq (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hX : ∀ k, Y X k ≠ .flex)
    (hI : X ∈ Igt n) :
    (negHalf (refl (ZnPath n X 1)), (KH X n m : ℝ) / n, (QH X n m : ℝ) / √(n : ℝ)) =
      lcPsi ((m : ℝ) / √(n : ℝ)) (negHalf (refl (ZnPath n X 1))) := by
  set γ := negHalf (refl (ZnPath n X 1)) with hγ
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hU1 : lcU γ 1 = cB (window X 1 n) .H / √(n : ℝ) := by
    have := (lc_lattice hn hX hI (j := n) le_rfl).1
    rwa [div_self hn0.ne'] at this
  by_cases hmn : m < cB (window X 1 n) .H
  · obtain ⟨hK0, hKn, hKm, hafter⟩ := KH_last hI hm hmn
    set K := KH X n m with hKdef
    have hKn' : K ≤ n := by omega
    have hlt : (m : ℝ) / √(n : ℝ) < lcU γ 1 := by
      rw [hU1]; exact div_lt_div_of_pos_right (by exact_mod_cast hmn) hs
    have hτ : lcTau ((m : ℝ) / √(n : ℝ)) γ = (K : ℝ) / n := by
      rw [lcTau_of_lt hlt]
      apply IsGreatest.csSup_eq
      refine ⟨Or.inr ⟨⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast hKn')⟩, ?_⟩, ?_⟩
      · rw [(lc_lattice hn hX hI hKn').1, hKm]
      · rintro x (rfl | ⟨⟨hx0, hx1⟩, hxu⟩)
        · positivity
        by_contra hxK
        push Not at hxK
        rw [lc_interp hn hX hx0 hx1] at hxu
        have hKx : (K : ℝ) < n * x := by
          rw [div_lt_iff₀ hn0] at hxK; linarith
        have hgt : (m : ℝ) < (linInterp (Dint X) (n * x)).1 := by
          refine lc_linInterp_gt (k1 := (K : ℤ)) (k2 := (n : ℤ)) ?_ ?_ (by exact_mod_cast hKx)
            (by push_cast; nlinarith)
          · intro k hk1 hk2
            obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k)
            have hj : j ≤ n := by omega
            rw [lc_dint hn hX hI hj]
            rcases eq_or_lt_of_le (show K ≤ j by omega) with hKj | hKj
            · rw [← hKj, hKm]
            · have := hafter j hKj hj
              exact_mod_cast (show m ≤ cB (window X 1 j) .H by omega)
          · intro k hk1 hk2
            obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k)
            have hj : j ≤ n := by omega
            rw [lc_dint hn hX hI hj]
            have := hafter j (by omega) hj
            exact_mod_cast (show m < cB (window X 1 j) .H by omega)
        rw [div_eq_inv_mul] at hxu
        have := le_of_mul_le_mul_left hxu (inv_pos.2 hs)
        linarith
    simp only [lcPsi, hτ]
    rw [(lc_lattice hn hX hI hKn').2]
    rfl
  · push Not at hmn
    have hK : KH X n m = 0 := by
      by_contra h0
      obtain ⟨hKP, hKn⟩ := KH_spec (Nat.pos_of_ne_zero h0)
      have := KPred_after hKP (j := n) (by omega) le_rfl
      omega
    have hτ : lcTau ((m : ℝ) / √(n : ℝ)) γ = 0 :=
      lcTau_of_le (by rw [hU1]; exact div_le_div_of_nonneg_right (by exact_mod_cast hmn) hs.le)
    have h0 := (lc_lattice hn hX hI (j := 0) (Nat.zero_le _)).2
    simp only [Nat.cast_zero, zero_div, ← hγ] at h0
    simp only [lcPsi, hτ, h0, QH, hK, Nat.cast_zero, zero_div]

end Discrete

/-- The conditional law of `(Zⁿ, K_{n,m}^H/n, Q_{n,m}^H/√n)` given `{I > n}`, on
`PathT × ℝ × ℝ` (`Zⁿ|_{[0,1]}` is represented in reversed time by `negHalf (refl Zⁿ)`). -/
def lcLaw (p : unitInterval) (n m : ℕ) : Measure (PathT × ℝ × ℝ) :=
  ((mu p)[|Igt n]).map (fun X => (negHalf (refl (ZnPath n X 1)), (KH X n m : ℝ) / n,
    (QH X n m : ℝ) / √(n : ℝ)))

lemma lcLaw_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    lcLaw p n m = (lcCondPath p n).map (lcPsi ((m : ℝ) / √(n : ℝ))) := by
  rw [lcCondPath, Measure.map_map (measurable_lcPsi _) (measurable_negZnR n), lcLaw]
  apply Measure.map_congr
  filter_upwards [ae_cond_mem (measurableSet_Igt n),
    cond_absolutelyContinuous.ae_le (ae_noflex p)] with X hI hX
  exact lc_triple_eq hn hm hX hI


/-! ### Reconciliation with `lastHit` -/

/-- On `{Û(1) > u}`, `τ̂_u` is the project's `lastHit (Û) u 1`. (Off this event `lcTau = 0`, as
`K_{n,m}^H = 0` in the discrete setting, while `lastHit` returns `1`.) -/
lemma lcTau_eq_lastHit {u : ℝ} {γ : PathT} (h : u < lcU γ 1) :
    lcTau u γ = lastHit (lcU γ) u 1 := by
  rw [lcTau_of_lt h]
  have h0 := lastHit_nonneg (lcU γ) u zero_le_one
  have h1 : lastHit (lcU γ) u 1 ≤ 1 :=
    (lastHit_le_iff zero_le_one le_rfl).2 fun s hs1 hs2 => absurd hs2 (not_le.2 hs1)
  refine le_antisymm ((lc_sSup_le_iff h0 γ).2 ((lastHit_le_iff h0 h1).1 le_rfl)) ?_
  exact (lastHit_le_iff (lc_sSup_nonneg u γ) (lc_sSup_le_one u γ)).2
    ((lc_sSup_le_iff (lc_sSup_nonneg u γ) γ).1 le_rfl)

/-! ### The imported premise -/

namespace Imported

/-- **The running minimum of the meander's first coordinate has no atoms** (imported).

Let `M̂` be the quadrant meander law of `GMS.Imported.MeanderLimit` (characterised by
`IsMeanderLaw`; it is the law of `t ↦ Ẑ(−t)`, `t ∈ [−1, 0]`, with `Ẑ = (Û, V̂)` the correlated
Brownian motion of eq. `eqn-bm-cov` conditioned to stay in the first quadrant up to time `1`).
Then for every level `u > 0` and every `a ∈ (0, 1]`,
`P(min_{s ∈ [a,1]} Û(s) = u) = 0`; in path coordinates, `M̂` gives no mass to
`{γ : (γ t).1 ≥ u for all t ≤ −a, with equality at some t ≤ −a}`.

Standard justification: by the Markov property of the meander at time `a > 0`
(Shimura 1985, Garbit 2009: after any positive time the meander is the Doob `h`-transform of the
Brownian motion killed on leaving the quadrant, and `Ẑ(a)` has a density), the law of
`Û|_{[a,1]}` is absolutely continuous with respect to that of a (time-shifted, scaled) Brownian
motion started from a point with a density; for Brownian motion the minimum over a fixed interval
has an absolutely continuous law (reflection principle, Mörters–Peres Thm 2.21). The case `a = 1`
is the statement that `Û(1)` has no atom. Equivalently: for fixed `u`, a.s. `Û(1) ≠ u` and `Û`
has no local minimum at level `u` (cf. Mörters–Peres Thm 2.11 for Brownian motion).
References: M. Shimura, J. Math. Kyoto Univ. 25 (1985) 433–443; R. Garbit, J. Math. Kyoto Univ.
49 (2009) 573–592; P. Mörters, Y. Peres, *Brownian Motion* (2010). -/
def MeanderMinNoAtom : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 →
    ∀ Mhat : Measure PathT, IsProbabilityMeasure Mhat → IsMeanderLaw P' B p Mhat →
      ∀ u : ℝ, 0 < u → ∀ a : ℝ, 0 < a → a ≤ 1 →
        Mhat {γ | (∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ -a → u ≤ (γ t).1) ∧
          ∃ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ -a ∧ (γ t).1 = u} = 0

end Imported

lemma lcLevEv_eq (u : ℝ) {a : ℝ} (ha : 0 ≤ a) : lcLevEv u a =
    {γ : PathT | (∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ -a → u ≤ (γ t).1) ∧
      ∃ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ -a ∧ (γ t).1 = u} := by
  ext γ
  constructor
  · rintro ⟨h1, s, hs1, hs2, hs3⟩
    refine ⟨fun t ht => ?_, ⟨lcPt s, by rw [coe_lcPt (by linarith) hs2]; linarith, hs3⟩⟩
    have := h1 (-(t : ℝ)) (by linarith) (by linarith [t.2.1])
    rwa [lcU, lcPt_neg] at this
  · rintro ⟨h1, t, ht, htu⟩
    refine ⟨fun s hs1 hs2 => h1 (lcPt s) (by rw [coe_lcPt (by linarith) hs2]; linarith),
      ⟨-(t : ℝ), by linarith, by linarith [t.2.1], ?_⟩⟩
    rw [lcU, lcPt_neg]; exact htu

/-! ### Lemma `prop-last-conv` -/

/-- **Lemma `prop-last-conv`, for a given limit law.** Let `M̂` be the weak limit of the
conditional laws of `Zⁿ` given `{I > n}` (tested on bounded `1`-Lipschitz functions, as produced
by GMS Theorem A.1), and suppose the running minimum of `Û` on each `[a, 1]` has no atom at any
`u > 0`. Then for all `ε > 0`, `C > 1` there is `n_*` such that for `n ≥ n_*` and every
`m ∈ [n^{1/2}/C, C n^{1/2}]`, the Lévy–Prokhorov distance between the conditional law of
`(Zⁿ, K_{n,m}^H/n, Q_{n,m}^H/n^{1/2})` given `{I > n}` and the law of
`(Ẑ, τ̂_{m/√n}, V̂(τ̂_{m/√n}))` under `M̂` is at most `ε`. -/
theorem last_conv_of {Mhat : Measure PathT} [IsProbabilityMeasure Mhat]
    (hconv : ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F →
      Tendsto (fun n : ℕ => (∫ X in {X | (window X 1 n).orders = []},
          F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) /
          (mu p {X | (window X 1 n).orders = []}).toReal)
        atTop (𝓝 (∫ γ, F γ ∂Mhat)))
    (hlev : ∀ u : ℝ, 0 < u → ∀ a : ℝ, 0 < a → a ≤ 1 →
      Mhat {γ | (∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ -a → u ≤ (γ t).1) ∧
          ∃ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ -a ∧ (γ t).1 = u} = 0)
    {ε : ℝ} (hε : 0 < ε) {C : ℝ} (hC : 1 < C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, √(n : ℝ) / C ≤ m → (m : ℝ) ≤ C * √(n : ℝ) →
      levyProkhorovDist (lcLaw p n m) (Mhat.map (lcPsi ((m : ℝ) / √(n : ℝ)))) ≤ ε := by
  have hC0 : 0 < C := by linarith
  have hlev' : ∀ u : ℝ, 0 < u → ∀ a : ℚ, 0 < (a : ℝ) → (a : ℝ) ≤ 1 →
      Mhat (lcLevEv u a) = 0 := fun u hu a h1 h2 => by
    rw [lcLevEv_eq u h1.le]; exact hlev u hu a h1 h2
  have hev := lc_uniform Mhat (lcCondPath p) (lc_LP_tendsto hconv) hlev' (a := 1 / C) (b := C)
    (by positivity) hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn m hm1 hm2 => ?_⟩
  obtain ⟨h, hn1⟩ := hN n hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hmpos : 1 ≤ m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
    exact_mod_cast this
  rw [lcLaw_eq hn1 hmpos]
  refine h _ ⟨?_, ?_⟩
  · rw [le_div_iff₀ hs, one_div_mul_eq_div]; exact hm1
  · rw [div_le_iff₀ hs]; exact hm2

section Main

variable (Shi : GMS.Imported.Shimura43) (Shi2 : GMS.Imported.Shimura2)
  (Sup : GMS.Imported.BMSupport) (MU : GMS.Imported.MeanderUniform)
  (MC : GMS.Imported.MinCDFCont) (ML : GMS.Imported.MeanderLimit)
  (MMA : Imported.MeanderMinNoAtom) (hSC : GMS.Imported.SheffieldCoupling)

include Shi Shi2 Sup MU MC ML MMA hSC in
/-- **Lemma `prop-last-conv`.** For `p ∈ (0, 1/2)` there is a probability law `M̂` on paths —
the quadrant meander, characterised as the weak limit of the conditional laws of `Zⁿ` given
`{I > n}` (GMS Theorem A.1) — such that for all `ε > 0`, `C > 1` there is `n_*` with: for
`n ≥ n_*` and every integer `m ∈ [n^{1/2}/C, C n^{1/2}]`,
`d_LP( law((Zⁿ, K_{n,m}^H/n, Q_{n,m}^H/n^{1/2}) | I > n), law(Ẑ, τ̂_{m/√n}, V̂(τ̂_{m/√n})) ) ≤ ε`. -/
theorem last_conv (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    ∃ Mhat : Measure PathT, IsProbabilityMeasure Mhat ∧
      (∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F →
        Tendsto (fun n : ℕ => (∫ X in {X | (window X 1 n).orders = []},
            F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) /
            (mu p {X | (window X 1 n).orders = []}).toReal)
          atTop (𝓝 (∫ γ, F γ ∂Mhat))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 1 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ,
        √(n : ℝ) / C ≤ m → (m : ℝ) ≤ C * √(n : ℝ) →
        levyProkhorovDist (lcLaw p n m) (Mhat.map (lcPsi ((m : ℝ) / √(n : ℝ)))) ≤ ε := by
  obtain ⟨Cc⟩ := hSC p hp0 hp1
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨Mhat, hMp, hMLaw, hconv⟩ :=
    no_order_conv_ML (P' := Cc.P) Shi Shi2 Sup MU MC ML Cc.B Cc.hB Cc.hind p hp0 hp1
  refine ⟨Mhat, hMp, hconv, fun ε hε C hC => last_conv_of hconv (fun u hu a h1 h2 =>
    MMA Cc.P (Bs Cc.B) (hB_s Cc.hB) (hind_s Cc.hind) p hp0 hp1 Mhat hMp hMLaw u hu a h1 h2) hε hC⟩

end Main

end FK2
end GMS
