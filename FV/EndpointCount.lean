import GMSFK2.Intro

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

noncomputable section

/-!
# FV Proposition `prop:cl-terminal-obstruction` (Section 16, l.5951-6018; FV_PLAN result 57)

Under `Q_n = P(· | E_n)`, `E_n = {X(1,2n) = ∅}` (`GMS.FK2.EmptyEvent n`), `u_n = P(E_n)`:

* **`cl_terminal_mark`**: `Q_n[X_{2n} = F] = 2p/(1+p)` (eq. `cl-terminal-mark`).
* **`cl_exact_terminal_candidate`**: `Q_n[τ_n^{1,2} = 2] = (p/4) u_{n-1}/u_n ≤ 2p/(1+p) < 1`
  (eq. `cl-exact-terminal-candidate`).
* `cl_tau_top_lower`: `Q_n[τ_n^{1,2} = +∞] ≥ (1-p)/(1+p)` uniformly in `n` (so the uncapped
  first-time claim fails at `a = 1, r = 2`, since the continuum `τ^{1,2} = 2`).
* `cl_tau_a_two`: `Q_n[τ_n^{2,r} < ∞] ≤ 2p/(1+p)` for every `r` (the obstruction at `a = 2`).

`τ_n^{a,r}` (`tauDisc`) is the uncapped first eligible time: smallest `i` with `na ≤ i ≤ 2n`,
`X_i = F`, `i - φ(i) ≥ nr - 1` (the discrete threshold of FV_PLAN issue 9), divided by `n`;
`+∞` if there is none. Here `φ` is Sheffield's bi-infinite match function `phi`; on `E_n` all
matches of orders in `[1,2n]` are internal (`fve_ep_internal`), as the paper uses.

Hypotheses: `p < 1` (the paper has `p ∈ (0,1/2)`), `n ≥ 1` (needed for `Q_n` and `u_{n-1}`).
The probability computations use independence of coordinates (`Sheffield.Proved.IS.indep_inter`)
and shift invariance (`IS.mp_shiftBy`) of Sheffield's `mu p`. No imported premises.
-/

namespace FV

open GMS.FK2

/-! ## Word-level helpers -/

lemma fve_ep_extractFirst_none {α : Type*} (P : α → Bool) :
    ∀ l : List α, (∀ y ∈ l, P y = false) → extractFirst P l = none
  | [], _ => rfl
  | a :: l, h => by
    simp only [extractFirst, h a (by simp), Bool.false_eq_true, ↓reduceIte]
    rw [fve_ep_extractFirst_none P l (fun y hy => h y (by simp [hy]))]

lemma fve_ep_isMatch_left {Y : Seq} {m n : ℤ} (h : IsMatch Y m n) : ∃ β, Y m = .burger β := by
  obtain ⟨-, β, hβ, -⟩ := h
  exact ⟨β, hβ⟩

lemma fve_ep_isMatch_right {Y : Seq} {m n : ℤ} (h : IsMatch Y m n) (β : Burger) :
    Y n ≠ .burger β := by
  rw [isMatch_iff_cases] at h
  rcases h.2 with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> simp

lemma fve_ep_phi_eq_some {Y : Seq} {j m : ℤ} : phi Y j = some m ↔ Matched Y j m := by
  constructor
  · exact Var.phi_some
  · intro h
    have hex : ∃ n, Matched Y j n := ⟨m, h⟩
    unfold phi
    simp only [hex, ↓reduceDIte]
    have hu : ∀ {m m' : ℤ}, Matched Y j m → Matched Y j m' → m = m' := by
      intro m m' h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact isMatch_unique Y h h'
      · obtain ⟨β, hβ⟩ := fve_ep_isMatch_left h
        exact absurd hβ (fve_ep_isMatch_right h' β)
      · obtain ⟨β, hβ⟩ := fve_ep_isMatch_left h'
        exact absurd hβ (fve_ep_isMatch_right h β)
      · exact isMatch_unique_left Y h h'
    exact congrArg some (hu hex.choose_spec h)

/-- `φ(i) = m` for a flexible order means `[m, i]` is a matched interval. -/
lemma fve_ep_phi_flex {Y : Seq} {i m : ℤ} (hi : Y i = .flex) (h : phi Y i = some m) :
    IsMatch Y m i := by
  rcases fve_ep_phi_eq_some.1 h with h | h
  · obtain ⟨β, hβ⟩ := fve_ep_isMatch_left h
    rw [hi] at hβ; cases hβ
  · exact h

lemma fve_ep_window_snoc (X : Seq) (c d : ℤ) (h : c ≤ d) :
    window X c d = (window X c (d - 1)).step (X d) := by
  unfold window
  rw [segment_snoc X c d h, reduce_snoc]

/-- The reduced word of a nonempty prefix; one step `X(c,d) = X(c,d-1)·X_d`.
A reduced word followed by an order reduces to `∅` iff it is a single burger fulfilling it. -/
lemma fve_ep_fill_eq_empty (r : Reduced) (o : Demand) :
    r.fill o = Reduced.empty ↔ ∃ y, r = ⟨[], [y]⟩ ∧ o.fills y = true := by
  constructor
  · intro h
    rcases fill_cases r o with ⟨h1, -⟩ | ⟨y, l1, l2, hb, h1, hf, -⟩
    · rw [h1] at h
      simp [Reduced.empty] at h
    · rw [h1] at h
      simp only [Reduced.empty, Reduced.mk.injEq, List.append_eq_nil_iff] at h
      obtain ⟨ho, rfl, rfl⟩ := h
      refine ⟨y, ?_, hf⟩
      rcases r with ⟨os, bs⟩
      simp only at ho hb
      rw [ho, hb]
      rfl
  · rintro ⟨y, rfl, hy⟩
    simp [Reduced.fill, extractLast, hy, Reduced.empty]

lemma fve_ep_step_burger_ne (r : Reduced) (b : Burger) : r.step (.burger b) ≠ Reduced.empty := by
  simp [Reduced.step, Reduced.empty]

/-- On `E_n` all matches of orders in `[1,2n]` are internal. -/
lemma fve_ep_internal {X : Seq} {n : ℕ} (hE : window X 1 (2 * n) = Reduced.empty) {i m : ℤ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * n) (h : IsMatch X m i) : 1 ≤ m := by
  by_contra hm
  replace hm : m < 1 := by omega
  have key : ∃ o : Demand, X i = o.toSym ∧
      ∀ y ∈ (window X (m + 1) (i - 1)).burgers, o.fills y = false := by
    rw [isMatch_iff_cases] at h
    have hb : ∀ y, y ∈ (window X (m + 1) (i - 1)).burgers →
        Sym.burger y ∈ (window X (m + 1) (i - 1)).toWord := fun y hy => by
      simp [Reduced.toWord, hy]
    rcases h.2 with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
    · refine ⟨.ord .H, h2, fun y hy => ?_⟩
      rcases h3 _ (hb y hy) with h | h
      · cases h; rfl
      · cases h
    · refine ⟨.ord .C, h2, fun y hy => ?_⟩
      rcases h3 _ (hb y hy) with h | h
      · cases h; rfl
      · cases h
    · exact ⟨.flex, h2, fun y hy => by cases h3 _ (hb y hy)⟩
    · exact ⟨.flex, h2, fun y hy => by cases h3 _ (hb y hy)⟩
  obtain ⟨o, ho, hno⟩ := key
  have hsuf : (window X 1 (i - 1)).burgers <:+ (window X (m + 1) (i - 1)).burgers := by
    unfold window
    rw [segment_append X (m + 1) 0 (i - 1) (by omega) (by omega)]
    exact burgers_suffix_reduce_append _ _
  have hfill : window X 1 i = ⟨(window X 1 (i - 1)).orders ++ [o], (window X 1 (i - 1)).burgers⟩ := by
    rw [fve_ep_window_snoc X 1 i hi1, ho, step_toSym]
    rcases fill_cases (window X 1 (i - 1)) o with ⟨h1, -⟩ | ⟨y, l1, l2, hb, -, hf, -⟩
    · exact h1
    · exfalso
      have := hno y (hsuf.subset (by rw [hb]; simp))
      rw [hf] at this; cases this
  have hpre : (window X 1 i).orders <+: (window X 1 (2 * n)).orders := by
    unfold window
    rw [segment_append X 1 i (2 * n) (by omega) hi2]
    exact orders_prefix_reduce_append _ _
  rw [hE, hfill] at hpre
  simp [Reduced.empty] at hpre

/-! ## The discrete first eligible times `τ_n^{a,r}` -/

/-- `i` is an eligible index for `τ_n^{a,r}`: `na ≤ i ≤ 2n`, `X_i = F`, and
`i - φ(i) ≥ nr - 1` (the discrete threshold, FV_PLAN issue 9). -/
def TauCand (n : ℕ) (a r : ℝ) (X : Seq) (i : ℕ) : Prop :=
  (n : ℝ) * a ≤ i ∧ i ≤ 2 * n ∧ X i = .flex ∧
    ∃ m : ℤ, phi X i = some m ∧ (n : ℝ) * r - 1 ≤ (i : ℝ) - m

/-- The smallest eligible index (`⊤` if there is none: uncapped search, empty infimum `+∞`). -/
def tauIdx (n : ℕ) (a r : ℝ) (X : Seq) : ℕ∞ := ⨅ (i : ℕ) (_ : TauCand n a r X i), (i : ℕ∞)

/-- `τ_n^{a,r} = (smallest eligible index)/n`, with value `+∞` if there is no eligible index. -/
def tauDisc (n : ℕ) (a r : ℝ) (X : Seq) : EReal :=
  if tauIdx n a r X = ⊤ then ⊤ else (((tauIdx n a r X).toNat : ℝ) / n : ℝ)

lemma fve_ep_tauIdx_eq_top {n : ℕ} {a r : ℝ} {X : Seq} (h : ∀ i, ¬ TauCand n a r X i) :
    tauIdx n a r X = ⊤ :=
  le_antisymm le_top (le_iInf₂ fun i hi => absurd hi (h i))

lemma fve_ep_tauIdx_eq {n : ℕ} {a r : ℝ} {X : Seq} {k : ℕ} (hk : TauCand n a r X k)
    (h : ∀ i, TauCand n a r X i → k ≤ i) : tauIdx n a r X = k :=
  le_antisymm (iInf₂_le k hk) (le_iInf₂ fun i hi => by exact_mod_cast h i hi)

lemma tauDisc_eq_two_iff {n : ℕ} (hn : 1 ≤ n) {a r : ℝ} {X : Seq} :
    tauDisc n a r X = ((2 : ℝ) : EReal) ↔ tauIdx n a r X = (2 * n : ℕ) := by
  unfold tauDisc
  have hn' : (n : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · rw [h]
    constructor
    · intro h'; exact absurd h' (EReal.coe_ne_top _).symm
    · intro h'; exact absurd h' (ENat.top_ne_natCast _)
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h
    rw [← hk]
    rw [ENat.toNat_natCast, EReal.coe_eq_coe_iff, Nat.cast_inj, div_eq_iff hn']
    constructor
    · intro e
      exact_mod_cast e
    · intro e
      rw [e]; push_cast; ring

/-- On `E_n` the only possible eligible index for `r = 2` is `i = 2n`, with `φ(2n) = 1`. -/
lemma fve_ep_cand_two {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hE : X ∈ EmptyEvent n) (i : ℕ) :
    TauCand n 1 2 X i ↔ i = 2 * n ∧ X (2 * n : ℕ) = .flex ∧ phi X (2 * n : ℕ) = some 1 := by
  constructor
  · rintro ⟨h1, h2, h3, m, hm, h4⟩
    have hM := fve_ep_phi_flex h3 hm
    have hm1 := fve_ep_internal (n := n) hE (i := (i : ℤ)) (by
      have : (1 : ℝ) ≤ i := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
      exact_mod_cast this) (by exact_mod_cast h2) hM
    have h4' : ((2 * n - 1 : ℤ) : ℝ) ≤ ((i - m : ℤ) : ℝ) := by push_cast; linarith
    have h4'' := Int.cast_le.1 h4'
    have hi : i = 2 * n := by omega
    have hm' : m = 1 := by omega
    subst hi hm'
    exact ⟨rfl, h3, hm⟩
  · rintro ⟨rfl, h3, hm⟩
    refine ⟨by push_cast; nlinarith [show (0 : ℝ) ≤ n from by positivity], le_rfl, h3, 1, hm, ?_⟩
    push_cast; linarith

/-- The terminal event: `X_1` is a burger, `X_2 ⋯ X_{2n-1}` reduces to `∅`, `X_{2n} = F`. -/
def TermEvent (n : ℕ) : Set Seq :=
  {X | (∃ β, X 1 = .burger β) ∧ window X 2 (2 * n - 1) = Reduced.empty ∧ X (2 * n) = .flex}

lemma fve_ep_stepLeft_burger_empty (β : Burger) :
    Reduced.stepLeft (.burger β) Reduced.empty = ⟨[], [β]⟩ := by
  simp [Reduced.stepLeft, Reduced.empty, extractFirst]

lemma fve_ep_term_sub {n : ℕ} (hn : 1 ≤ n) : TermEvent n ⊆ EmptyEvent n := by
  rintro X ⟨⟨β, hβ⟩, hw, hF⟩
  show window X 1 (2 * (n : ℤ)) = _
  rw [fve_ep_window_snoc X 1 _ (by omega)]
  unfold window
  rw [segment_cons X 1 _ (by omega), show (1 : ℤ) + 1 = 2 from rfl, hβ, ← stepLeft_reduce]
  unfold window at hw
  rw [hw, fve_ep_stepLeft_burger_empty, hF]
  simp [Reduced.step, Reduced.fill, extractLast, Demand.fills, Reduced.empty]

lemma fve_ep_term_of_match {X : Seq} {n : ℕ} (hn : 1 ≤ n) (hE : X ∈ EmptyEvent n)
    (hF : X (2 * (n : ℤ)) = .flex) (β : Burger) (h1 : X 1 = .burger β)
    (h3 : ∀ s ∈ (window X (1 + 1) (2 * (n : ℤ) - 1)).toWord, s = .order β.swap) :
    window X 2 (2 * (n : ℤ) - 1) = Reduced.empty := by
  have hE' : window X 1 (2 * (n : ℤ)) = Reduced.empty := hE
  rw [fve_ep_window_snoc X 1 _ (by omega), hF] at hE'
  unfold window at hE'
  rw [segment_cons X 1 _ (by omega), show (1 : ℤ) + 1 = 2 from rfl, h1,
    ← stepLeft_reduce] at hE'
  have h3' : ∀ s ∈ (window X 2 (2 * (n : ℤ) - 1)).toWord, s = .order β.swap := h3
  generalize hr : window X 2 (2 * (n : ℤ) - 1) = r at h3' ⊢
  unfold window at hr
  rw [hr] at hE'
  rcases r with ⟨os, bs⟩
  have hbs : bs = [] := by
    rcases bs with _ | ⟨y, ys⟩
    · rfl
    · have := h3' (.burger y) (by simp [Reduced.toWord])
      cases this
  subst hbs
  have hos : ∀ d ∈ os, d.fills β = false := fun d hd =>
    ord_back d β (h3' d.toSym (by simp [Reduced.toWord, hd]))
  rw [show Reduced.stepLeft (.burger β) (⟨os, []⟩ : Reduced) = ⟨os, [β]⟩ by
    simp [Reduced.stepLeft, fve_ep_extractFirst_none _ os hos]] at hE'
  simp [Reduced.step, Reduced.fill, extractLast, Demand.fills, Reduced.empty] at hE'
  rw [hE']; rfl

/-- On `E_n`: `τ_n^{1,2} = 2` iff the terminal event holds. -/
lemma fve_ep_tau_two_iff {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hE : X ∈ EmptyEvent n) :
    tauDisc n 1 2 X = ((2 : ℝ) : EReal) ↔ X ∈ TermEvent n := by
  rw [tauDisc_eq_two_iff hn]
  have hcast : ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by push_cast; ring
  constructor
  · intro h
    have hc : TauCand n 1 2 X (2 * n) := by
      by_contra hc
      have : tauIdx n 1 2 X = ⊤ := fve_ep_tauIdx_eq_top fun i hi => by
        have := ((fve_ep_cand_two hn hE i).1 hi).1
        subst this; exact hc hi
      rw [this] at h; exact ENat.top_ne_natCast _ h
    obtain ⟨-, hF, hphi⟩ := (fve_ep_cand_two hn hE _).1 hc
    rw [hcast] at hF hphi
    have hM := fve_ep_phi_flex hF hphi
    rw [isMatch_iff_cases] at hM
    obtain ⟨-, hM⟩ := hM
    rcases hM with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
    · rw [hF] at h2; cases h2
    · rw [hF] at h2; cases h2
    · exact ⟨⟨_, h1⟩, fve_ep_term_of_match hn hE hF .H h1 h3, hF⟩
    · exact ⟨⟨_, h1⟩, fve_ep_term_of_match hn hE hF .C h1 h3, hF⟩
  · intro hT
    obtain ⟨⟨β, hβ⟩, hw, hF⟩ := hT
    have hM : IsMatch X 1 (2 * (n : ℤ)) := by
      rw [isMatch_iff_cases]
      refine ⟨by omega, ?_⟩
      have hw' : window X (1 + 1) (2 * (n : ℤ) - 1) = Reduced.empty := hw
      cases β
      · exact Or.inr (Or.inr (Or.inr ⟨hβ, hF, by rw [hw']; simp [Reduced.toWord, Reduced.empty]⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hβ, hF, by rw [hw']; simp [Reduced.toWord, Reduced.empty]⟩))
    apply fve_ep_tauIdx_eq
    · rw [fve_ep_cand_two hn hE, hcast]
      exact ⟨rfl, hF, fve_ep_phi_eq_some.2 (Or.inr hM)⟩
    · intro i hi
      exact ((fve_ep_cand_two hn hE i).1 hi).1.ge

/-! ## Probabilities -/

lemma fve_ep_mu_coord (p : unitInterval) (i : ℤ) (s : Sym) :
    mu p {X : Seq | X i = s} = ENNReal.ofReal (symWeight (p : ℝ) s) := by
  have hmap := Measure.infinitePi_map_eval (fun _ : ℤ => symLaw p) i
  have e : {X : Seq | X i = s} = (fun X : Seq => X i) ⁻¹' {s} := rfl
  rw [e, mu, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton s), hmap,
    Sheffield.Proved.symLaw_singleton]

lemma fve_ep_dep_coord (i : ℤ) (s : Sym) : IS.DepOn {i} {X : Seq | X i = s} := by
  intro X X' h
  show X i = s ↔ X' i = s
  rw [h i (Finset.mem_singleton_self i)]

lemma fve_ep_dep_window (c d : ℤ) (R : Set Reduced) :
    IS.DepOn (Finset.Icc c d) {X : Seq | window X c d ∈ R} := by
  intro X X' h
  show _ ∈ R ↔ _ ∈ R
  rw [window_congr (fun i h1 h2 => h i (Finset.mem_Icc.2 ⟨h1, h2⟩)) le_rfl]

lemma fve_ep_dep_mono {S T : Finset ℤ} (hST : S ⊆ T) {A : Set Seq} (h : IS.DepOn S A) :
    IS.DepOn T A := fun X X' hX => h X X' (fun i hi => hX i (hST hi))

lemma fve_ep_dep_inter {S : Finset ℤ} {A B : Set Seq} (hA : IS.DepOn S A) (hB : IS.DepOn S B) :
    IS.DepOn S (A ∩ B) := fun X X' h => and_congr (hA X X' h) (hB X X' h)

lemma fve_ep_meas_empty (n : ℕ) : MeasurableSet (EmptyEvent n) :=
  IS.DepOn.measurableSet (fve_ep_dep_window 1 (2 * n) {Reduced.empty})

/-- The prefix event: `X(1, 2n-1)` is a single burger that the order `o` can fill. -/
def fve_ep_Pre (n : ℕ) (o : Demand) : Set Seq :=
  {X | window X 1 (2 * n - 1) ∈ {r : Reduced | ∃ y, r = ⟨[], [y]⟩ ∧ o.fills y = true}}

lemma fve_ep_E_inter {n : ℕ} (hn : 1 ≤ n) (o : Demand) :
    EmptyEvent n ∩ {X | X (2 * n) = o.toSym} = fve_ep_Pre n o ∩ {X | X (2 * n) = o.toSym} := by
  ext X
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, EmptyEvent, fve_ep_Pre]
  constructor
  · rintro ⟨hE, ho⟩
    rw [fve_ep_window_snoc X 1 _ (by omega), ho, step_toSym, fve_ep_fill_eq_empty] at hE
    exact ⟨hE, ho⟩
  · rintro ⟨hP, ho⟩
    rw [fve_ep_window_snoc X 1 _ (by omega), ho, step_toSym, fve_ep_fill_eq_empty]
    exact ⟨hP, rfl⟩

lemma fve_ep_mu_E_inter (p : unitInterval) {n : ℕ} (hn : 1 ≤ n) (o : Demand) :
    mu p (EmptyEvent n ∩ {X | X (2 * n) = o.toSym}) =
      mu p (fve_ep_Pre n o) * ENNReal.ofReal (symWeight (p : ℝ) o.toSym) := by
  rw [fve_ep_E_inter hn, ← fve_ep_mu_coord]
  exact IS.indep_inter p (S := Finset.Icc 1 (2 * n - 1)) (T := {2 * (n : ℤ)})
    (A := fve_ep_Pre n o) (by rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega)
    (fve_ep_dep_window _ _ _) (fve_ep_dep_coord _ _)

lemma fve_ep_Pre_flex (n : ℕ) :
    fve_ep_Pre n .flex = fve_ep_Pre n (.ord .C) ∪ fve_ep_Pre n (.ord .H) := by
  ext X
  simp only [fve_ep_Pre, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, -⟩
    cases y
    · exact Or.inl ⟨.C, hy, rfl⟩
    · exact Or.inr ⟨.H, hy, rfl⟩
  · rintro (⟨y, hy, -⟩ | ⟨y, hy, -⟩) <;> exact ⟨y, hy, rfl⟩

lemma fve_ep_Pre_meas (n : ℕ) (o : Demand) : MeasurableSet (fve_ep_Pre n o) :=
  IS.DepOn.measurableSet (fve_ep_dep_window _ _ _)

lemma fve_ep_Pre_disj (n : ℕ) : Disjoint (fve_ep_Pre n (.ord .C)) (fve_ep_Pre n (.ord .H)) := by
  rw [Set.disjoint_left]
  rintro X ⟨y, hy, hf⟩ ⟨y', hy', hf'⟩
  rw [hy] at hy'
  simp only [Reduced.mk.injEq, List.cons.injEq, and_true, true_and] at hy'
  subst hy'
  cases y <;> simp [Demand.fills] at hf hf'

lemma fve_ep_E_decomp {n : ℕ} (hn : 1 ≤ n) :
    EmptyEvent n = (EmptyEvent n ∩ {X | X (2 * n) = Demand.flex.toSym}) ∪
      ((EmptyEvent n ∩ {X | X (2 * n) = (Demand.ord .C).toSym}) ∪
        (EmptyEvent n ∩ {X | X (2 * n) = (Demand.ord .H).toSym})) := by
  ext X
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Demand.toSym]
  constructor
  · intro hE
    have hE' : window X 1 (2 * (n : ℤ)) = Reduced.empty := hE
    rw [fve_ep_window_snoc X 1 _ (by omega)] at hE'
    rcases hx : X (2 * n) with b | b | _
    · rw [hx] at hE'; exact absurd hE' (fve_ep_step_burger_ne _ b)
    · cases b
      · exact Or.inr (Or.inl ⟨hE, rfl⟩)
      · exact Or.inr (Or.inr ⟨hE, rfl⟩)
    · exact Or.inl ⟨hE, rfl⟩
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact h

lemma fve_ep_meas_coord (i : ℤ) (s : Sym) : MeasurableSet {X : Seq | X i = s} :=
  IS.DepOn.measurableSet (fve_ep_dep_coord i s)

/-- Real form: `P(E_n, X_{2n} = F) = S·p/2` and `P(E_n) = S·(p/2 + (1-p)/4)`. -/
lemma fve_ep_mark_real (p : unitInterval) {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : ℝ, 0 ≤ S ∧ (mu p (EmptyEvent n ∩ {X | X (2 * n) = .flex})).toReal = S * (p / 2) ∧
      (mu p (EmptyEvent n)).toReal = S * (p / 2 + (1 - p) / 4) := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  set x := (mu p (fve_ep_Pre n (.ord .C))).toReal
  set y := (mu p (fve_ep_Pre n (.ord .H))).toReal
  have hF : (mu p (EmptyEvent n ∩ {X | X (2 * n) = Demand.flex.toSym})).toReal = (x + y) * (p / 2) := by
    rw [fve_ep_mu_E_inter p hn, fve_ep_Pre_flex, measure_union (fve_ep_Pre_disj n)
      (fve_ep_Pre_meas _ _), ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _), ENNReal.toReal_ofReal (by simp [symWeight, Demand.toSym]; linarith)]
    simp only [symWeight, Demand.toSym, x, y]
  have hO : ∀ β : Burger, (mu p (EmptyEvent n ∩ {X | X (2 * n) = (Demand.ord β).toSym})).toReal =
      (mu p (fve_ep_Pre n (.ord β))).toReal * ((1 - p) / 4) := by
    intro β
    rw [fve_ep_mu_E_inter p hn, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by simp [symWeight, Demand.toSym]; linarith)]
    simp [symWeight, Demand.toSym]
  refine ⟨x + y, by positivity, hF, ?_⟩
  have hm : ∀ o : Demand, MeasurableSet (EmptyEvent n ∩ {X | X (2 * n) = o.toSym}) := fun o =>
    (fve_ep_meas_empty n).inter (fve_ep_meas_coord _ _)
  have hd : ∀ o o' : Demand, o ≠ o' →
      Disjoint (EmptyEvent n ∩ {X | X (2 * n) = o.toSym}) (EmptyEvent n ∩ {X | X (2 * n) = o'.toSym}) := by
    intro o o' h
    rw [Set.disjoint_left]
    rintro X ⟨-, h1⟩ ⟨-, h2⟩
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact h (by cases o <;> cases o' <;> simp_all [Demand.toSym])
  conv_lhs => rw [fve_ep_E_decomp hn]
  rw [measure_union (Set.disjoint_union_right.2 ⟨hd _ _ (by simp), hd _ _ (by simp)⟩)
      ((hm _).union (hm _)),
    measure_union (hd _ _ (by simp)) (hm _),
    ENNReal.toReal_add (measure_ne_top _ _) (by finiteness),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hF, hO, hO]
  ring

/-- `u_n = P(E_n) > 0` for `p < 1`. -/
lemma fve_ep_u_pos (p : unitInterval) (hp : (p : ℝ) < 1) (n : ℕ) : mu p (EmptyEvent n) ≠ 0 := by
  induction n with
  | zero =>
    have : EmptyEvent 0 = Set.univ := by
      ext X
      simp only [EmptyEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      unfold window Sheffield.segment
      simp [reduce]
    rw [this]; simp
  | succ n ih =>
    have hsub : EmptyEvent n ∩ ({X : Seq | X (2 * n + 1) = .burger .H} ∩
        {X : Seq | X (2 * n + 2) = .order .H}) ⊆ EmptyEvent (n + 1) := by
      rintro X ⟨hE, h1, h2⟩
      simp only [Set.mem_ofPred_eq] at h1 h2
      show window X 1 (2 * ((n + 1 : ℕ) : ℤ)) = _
      have hE' : window X 1 (2 * (n : ℤ)) = Reduced.empty := hE
      rw [fve_ep_window_snoc X 1 _ (by omega), fve_ep_window_snoc X 1 (2 * ((n + 1 : ℕ) : ℤ) - 1) (by omega),
        show 2 * ((n + 1 : ℕ) : ℤ) - 1 - 1 = 2 * (n : ℤ) by push_cast; ring, hE',
        show 2 * ((n + 1 : ℕ) : ℤ) - 1 = 2 * n + 1 by push_cast; ring, h1,
        show 2 * ((n + 1 : ℕ) : ℤ) = 2 * n + 2 by push_cast; ring, h2]
      simp [Reduced.step, Reduced.fill, extractLast, Demand.fills, Reduced.empty]
    have hpair := IS.indep_inter p (S := {2 * (n : ℤ) + 1}) (T := {2 * (n : ℤ) + 2})
      (by rw [Finset.disjoint_singleton]; omega) (fve_ep_dep_coord _ (.burger .H))
      (fve_ep_dep_coord _ (.order .H))
    have hall := IS.indep_inter p (S := Finset.Icc 1 (2 * n)) (T := Finset.Icc (2 * (n : ℤ) + 1) (2 * n + 2))
      (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega)
      (fve_ep_dep_window 1 (2 * n) {Reduced.empty})
      (fve_ep_dep_inter
        (fve_ep_dep_mono (by intro i; simp; omega) (fve_ep_dep_coord (2 * (n : ℤ) + 1) (.burger .H)))
        (fve_ep_dep_mono (by intro i; simp; omega) (fve_ep_dep_coord (2 * (n : ℤ) + 2) (.order .H))))
    intro h0
    have := measure_mono_null hsub h0
    have e : EmptyEvent n = {X : Seq | window X 1 (2 * n) ∈ ({Reduced.empty} : Set Reduced)} := rfl
    rw [← e] at hall
    rw [hall, hpair, fve_ep_mu_coord, fve_ep_mu_coord] at this
    simp only [mul_eq_zero, ENNReal.ofReal_eq_zero, symWeight] at this
    rcases this with h | h | h
    · exact ih h
    · norm_num at h
    · linarith

/-- `P(X_1 burger, X(2,2n-1) = ∅, X_{2n} = F) = (1/2)(p/2) u_{n-1}`. -/
lemma fve_ep_mu_term (p : unitInterval) {n : ℕ} (hn : 1 ≤ n) :
    (mu p (TermEvent n)).toReal = p / 4 * (mu p (EmptyEvent (n - 1))).toReal := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  let A1 : Set Seq := {X | X 1 = .burger .C} ∪ {X | X 1 = .burger .H}
  let A2 : Set Seq := {X | window X 2 (2 * n - 1) ∈ ({Reduced.empty} : Set Reduced)}
  let A3 : Set Seq := {X | X (2 * n) = .flex}
  have e : TermEvent n = A1 ∩ (A2 ∩ A3) := by
    ext X
    simp only [TermEvent, A1, A2, A3, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨β, hβ⟩, h2, h3⟩
      refine ⟨?_, h2, h3⟩
      cases β
      · exact Or.inl hβ
      · exact Or.inr hβ
    · rintro ⟨h1 | h1, h2, h3⟩
      · exact ⟨⟨_, h1⟩, h2, h3⟩
      · exact ⟨⟨_, h1⟩, h2, h3⟩
  have hA1 : IS.DepOn {1} A1 := fun X X' h =>
    or_congr (fve_ep_dep_coord 1 _ X X' h) (fve_ep_dep_coord 1 _ X X' h)
  have hA23 : IS.DepOn (Finset.Icc 2 (2 * n)) (A2 ∩ A3) :=
    fve_ep_dep_inter (fve_ep_dep_mono (by intro i; simp; omega) (fve_ep_dep_window 2 (2 * n - 1) _))
      (fve_ep_dep_mono (by intro i; simp; omega) (fve_ep_dep_coord (2 * (n : ℤ)) .flex))
  have h1 := IS.indep_inter p (by simp) hA1 hA23
  have h2 := IS.indep_inter p (S := Finset.Icc 2 (2 * n - 1)) (T := {2 * (n : ℤ)})
    (A := A2) (B := A3)
    (by rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega)
    (fve_ep_dep_window 2 (2 * n - 1) {Reduced.empty}) (fve_ep_dep_coord (2 * (n : ℤ)) .flex)
  have hA1m : mu p A1 = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by
    rw [measure_union _ (fve_ep_meas_coord _ _), fve_ep_mu_coord, fve_ep_mu_coord]
    · rfl
    · rw [Set.disjoint_left]; intro X h h'
      simp only [Set.mem_ofPred_eq] at h h'; rw [h] at h'; cases h'
  -- shift invariance: `A2 = θ⁻¹ E_{n-1}`
  have hA2 : mu p A2 = mu p (EmptyEvent (n - 1)) := by
    have hpre : A2 = IS.shiftBy 1 ⁻¹' EmptyEvent (n - 1) := by
      ext X
      simp only [A2, EmptyEvent, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      unfold window
      have := IS.seg_shift X 1 (2 * (n - 1))
      rw [show (2 * ((n - 1 : ℕ) : ℤ)) = ((2 * (n - 1) : ℕ) : ℤ) by push_cast; ring, this,
        show (1 : ℤ) + 1 = 2 from rfl,
        show (1 : ℤ) + ((2 * (n - 1) : ℕ) : ℤ) = 2 * n - 1 by push_cast [Nat.cast_sub hn]; ring]
    rw [hpre]
    exact (IS.mp_shiftBy p 1).measure_preimage (fve_ep_meas_empty _).nullMeasurableSet
  rw [e, h1, h2, hA1m, hA2, fve_ep_mu_coord]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by simp [symWeight]; positivity)]
  simp only [symWeight]
  ring

lemma fve_ep_term_sub_flex {n : ℕ} (hn : 1 ≤ n) :
    TermEvent n ⊆ EmptyEvent n ∩ {X | X (2 * n) = .flex} :=
  fun _ hX => ⟨fve_ep_term_sub hn hX, hX.2.2⟩

lemma fve_ep_meas_term (n : ℕ) : MeasurableSet (TermEvent n) := by
  have e : TermEvent n = ({X | X 1 = .burger .C} ∪ {X | X 1 = .burger .H}) ∩
      ({X | window X 2 (2 * n - 1) ∈ ({Reduced.empty} : Set Reduced)} ∩ {X | X (2 * n) = .flex}) := by
    ext X
    simp only [TermEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨β, hβ⟩, h2, h3⟩
      exact ⟨by cases β <;> simp_all, h2, h3⟩
    · rintro ⟨h1 | h1, h2, h3⟩ <;> exact ⟨⟨_, h1⟩, h2, h3⟩
  rw [e]
  exact ((fve_ep_meas_coord _ _).union (fve_ep_meas_coord _ _)).inter
    ((IS.DepOn.measurableSet (fve_ep_dep_window _ _ _)).inter (fve_ep_meas_coord _ _))

/-! ## Proposition `prop:cl-terminal-obstruction` -/

/-- **Proposition `prop:cl-terminal-obstruction`, eq. `(cl-terminal-mark)`:**
`Q_n[X_{2n} = F] = 2p/(1+p)`, where `Q_n = P(· | E_n)`. -/
theorem cl_terminal_mark (p : unitInterval) (hp : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) :
    ((mu p)[{X | X (2 * n) = .flex} | EmptyEvent n]).toReal = 2 * p / (1 + p) := by
  obtain ⟨S, hS, hF, hE⟩ := fve_ep_mark_real p hn
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hu : (mu p (EmptyEvent n)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨fve_ep_u_pos p hp n, measure_ne_top _ _⟩
  rw [cond_apply (fve_ep_meas_empty n), ENNReal.toReal_mul, ENNReal.toReal_inv, hF]
  rw [hE] at hu ⊢
  have hS0 : S ≠ 0 := by rintro rfl; simp at hu
  field_simp
  ring

/-- **Proposition `prop:cl-terminal-obstruction`, eq. `(cl-exact-terminal-candidate)`:** with
`u_n = P(E_n)`, `Q_n[τ_n^{1,2} = 2] = (p/4) u_{n-1}/u_n ≤ 2p/(1+p) < 1` (uncapped `τ`, empty
infimum `+∞`, discrete threshold `i - φ(i) ≥ nr - 1`). -/
theorem cl_exact_terminal_candidate (p : unitInterval) (hp : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) :
    ((mu p)[{X | tauDisc n 1 2 X = ((2 : ℝ) : EReal)} | EmptyEvent n]).toReal =
        p / 4 * (mu p (EmptyEvent (n - 1))).toReal / (mu p (EmptyEvent n)).toReal ∧
      p / 4 * (mu p (EmptyEvent (n - 1))).toReal / (mu p (EmptyEvent n)).toReal ≤ 2 * p / (1 + p) ∧
      2 * (p : ℝ) / (1 + p) < 1 := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hinter : EmptyEvent n ∩ {X | tauDisc n 1 2 X = ((2 : ℝ) : EReal)} = TermEvent n := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hE, h⟩; exact (fve_ep_tau_two_iff hn hE).1 h
    · intro h
      have hE := fve_ep_term_sub hn h
      exact ⟨hE, (fve_ep_tau_two_iff hn hE).2 h⟩
  have hu : 0 < (mu p (EmptyEvent n)).toReal :=
    ENNReal.toReal_pos (fve_ep_u_pos p hp n) (measure_ne_top _ _)
  have h1 : ((mu p)[{X | tauDisc n 1 2 X = ((2 : ℝ) : EReal)} | EmptyEvent n]).toReal =
      p / 4 * (mu p (EmptyEvent (n - 1))).toReal / (mu p (EmptyEvent n)).toReal := by
    rw [cond_apply (fve_ep_meas_empty n), hinter, ENNReal.toReal_mul, ENNReal.toReal_inv,
      fve_ep_mu_term p hn]
    ring
  refine ⟨h1, ?_, by rw [div_lt_one (by linarith)]; linarith⟩
  rw [← h1, ← cl_terminal_mark p hp hn]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [cond_apply (fve_ep_meas_empty n), cond_apply (fve_ep_meas_empty n), hinter]
  gcongr
  exact (fve_ep_term_sub_flex hn).trans (fun X h => h)

/-- The consequence used in the paper: under `Q_n`, `τ_n^{1,2} = +∞` with probability at least
`(1-p)/(1+p)`, uniformly in `n`, whereas the continuum `τ^{1,2} = 2`. -/
theorem cl_tau_top_lower (p : unitInterval) (hp : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 - p) / (1 + p) ≤ ((mu p)[{X | tauDisc n 1 2 X = ⊤} | EmptyEvent n]).toReal := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hinter : EmptyEvent n ∩ {X | tauDisc n 1 2 X = ⊤} = EmptyEvent n \ TermEvent n := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨hE, h⟩
      refine ⟨hE, fun hT => ?_⟩
      rw [(fve_ep_tau_two_iff hn hE).2 hT] at h
      exact EReal.coe_ne_top _ h
    · rintro ⟨hE, hT⟩
      refine ⟨hE, ?_⟩
      have htop : tauIdx n 1 2 X = ⊤ := by
        apply fve_ep_tauIdx_eq_top
        intro i hi
        obtain ⟨rfl, hF, hphi⟩ := (fve_ep_cand_two hn hE i).1 hi
        apply hT
        refine (fve_ep_tau_two_iff hn hE).1 ((tauDisc_eq_two_iff hn).2 ?_)
        exact fve_ep_tauIdx_eq hi (fun j hj => ((fve_ep_cand_two hn hE j).1 hj).1.ge)
      simp only [tauDisc, htop, ↓reduceIte]
  have hT := (cl_exact_terminal_candidate p hp hn)
  have hu : 0 < (mu p (EmptyEvent n)).toReal :=
    ENNReal.toReal_pos (fve_ep_u_pos p hp n) (measure_ne_top _ _)
  rw [cond_apply (fve_ep_meas_empty n), hinter,
    measure_sdiff (fve_ep_term_sub hn) (fve_ep_meas_term n).nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le
      (measure_mono (fve_ep_term_sub hn)) (measure_ne_top _ _), fve_ep_mu_term p hn]
  have key := hT.2.1
  rw [div_le_iff₀ hu] at key
  rw [le_inv_mul_iff₀ hu]
  have : (1 - (p : ℝ)) / (1 + p) = 1 - 2 * p / (1 + p) := by field_simp; ring
  rw [this]
  nlinarith

/-- The endpoint `a = 2`: any finite candidate must be `i = 2n` with `X_{2n} = F`, so
`Q_n[τ_n^{2,r} < ∞] ≤ 2p/(1+p) < 1` for every `r`, whereas `τ^{2,r} = 2`. -/
theorem cl_tau_a_two (p : unitInterval) (hp : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    ((mu p)[{X | tauDisc n 2 r X ≠ ⊤} | EmptyEvent n]).toReal ≤ 2 * p / (1 + p) := by
  rw [← cl_terminal_mark p hp hn]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [cond_apply (fve_ep_meas_empty n), cond_apply (fve_ep_meas_empty n)]
  gcongr with X
  intro hX
  have hne : tauIdx n 2 r X ≠ ⊤ := by
    intro h; apply hX; simp only [tauDisc, h, ↓reduceIte]
  by_contra hc
  apply hne
  apply fve_ep_tauIdx_eq_top
  rintro i ⟨h1, h2, h3, -⟩
  have hi : i = 2 * n := by
    have : ((2 * n : ℕ) : ℝ) ≤ i := by push_cast; linarith
    have := Nat.cast_le.1 this
    have := Nat.cast_le.1 h2
    omega
  subst hi
  apply hc
  have : ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by push_cast; ring
  rw [this] at h3
  exact h3

end FV

