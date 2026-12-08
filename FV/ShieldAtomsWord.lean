import FV.ShieldAtomsBase

/-!
# FV §5.1: deterministic structure of the backward atom decomposition

Source: `source/finite_volume_proof_reviewed.tex`, l.1556-1640.

* `fvd_A_fold_counts`, `fvd_A_concat_counts`: counts of a reduced word after typed orders act
  on it (one-dimensional reduction, colour by colour).
* `fvd_A_exc_struct`: the reduction of an `F`-excursion `X(m,n)` (`X_n = F` matched to the burger
  `X_m = b`) consists of `b.swap`-orders only, and every proper backward prefix `X(a,n)`,
  `m < a`, has no burger (l.1561-1569).
* `fvd_A_core`: at atom boundaries `t_n`, `X(-t_n,-1)` has no `F`, `N_b = -min_{i≤n} S^b_i` and
  the number of `b`-orders is `S^b_n - min_{i≤n} S^b_i` (eq. `rw-reflection`).
* `fvd_A_inside`: inside an atom the burger stack does not change (no record inside an atom).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA
open scoped Classical ENNReal

noncomputable section

namespace FV

open Sheffield.Proved.VC (shiftBy)

/-! ## Counts under typed orders -/

lemma fvd_A_fold_counts (b : Burger) : ∀ (l : List Demand), Demand.flex ∉ l → ∀ r : Reduced,
    cB (l.foldl Reduced.fill r) b = cB r b - l.count (.ord b) ∧
    cO (l.foldl Reduced.fill r) b = cO r b + (l.count (.ord b) - cB r b) ∧
    cF (l.foldl Reduced.fill r) = cF r := by
  intro l
  induction l with
  | nil => intro _ r; simp
  | cons o l ih =>
    intro hl r
    have hl' : Demand.flex ∉ l := fun h => hl (List.mem_cons_of_mem _ h)
    obtain ⟨c, rfl⟩ : ∃ c, o = .ord c := by
      rcases o with c | _
      · exact ⟨c, rfl⟩
      · exact absurd (List.mem_cons_self) hl
    obtain ⟨h1, h2, h3⟩ := ih hl' (r.fill (.ord c))
    simp only [List.foldl_cons, List.count_cons, beq_iff_eq, Demand.ord.injEq]
    rw [h1, h2, h3]
    rcases fill_cases r (.ord c) with ⟨y, hy, hord, hcnt⟩ | ⟨hcb, hord, hbur⟩
    · have hyc : y = c := (fills_ord c y).1 hy
      subst hyc
      have eb := hcnt b
      have ec := hcnt y
      simp only [ite_true] at ec
      have oo : ∀ b', cO (r.fill (.ord y)) b' = cO r b' := fun b' => by simp only [cO, hord]
      have of : cF (r.fill (.ord y)) = cF r := by simp only [cF, hord]
      rw [oo, of]
      by_cases hb : y = b
      · subst hb; simp only [ite_true]
        refine ⟨?_, ?_, ?_⟩ <;> first | omega | trivial
      · simp only [hb, ite_false, add_zero] at eb ⊢
        refine ⟨?_, ?_, ?_⟩ <;> first | omega | trivial
    · have hc0 : cB r c = 0 := hcb c ((fills_ord c c).2 rfl)
      have bb : ∀ b', cB (r.fill (.ord c)) b' = cB r b' := fun b' => by simp only [cB, hbur]
      have oo : ∀ b', cO (r.fill (.ord c)) b' = cO r b' + (if c = b' then 1 else 0) := by
        intro b'
        simp only [cO, hord, List.count_append, List.count_singleton, beq_iff_eq,
          Demand.ord.injEq]
      have of : cF (r.fill (.ord c)) = cF r := by
        simp only [cF, hord, List.count_append, List.count_singleton]; simp
      rw [bb, oo, of]
      by_cases hb : c = b
      · subst hb; simp only [ite_true]
        refine ⟨?_, ?_, ?_⟩ <;> first | omega | trivial
      · simp only [hb, ite_false, add_zero]
        refine ⟨?_, ?_, ?_⟩ <;> first | omega | trivial

lemma fvd_A_concat_counts (r t : Reduced) (ht : cF t = 0) (b : Burger) :
    cB (GMS.FK2.concatR r t) b = (cB r b - cO t b) + cB t b ∧
    cO (GMS.FK2.concatR r t) b = cO r b + (cO t b - cB r b) ∧
    cF (GMS.FK2.concatR r t) = cF r := by
  have hfl : Demand.flex ∉ t.orders := fun h => by
    have := List.count_pos_iff.2 h; unfold cF at ht; omega
  obtain ⟨h1, h2, h3⟩ := fvd_A_fold_counts b t.orders hfl r
  refine ⟨?_, ?_, ?_⟩
  · simp only [cB, GMS.FK2.concatR, List.count_append] at h1 ⊢
    rw [h1]; rfl
  · simp only [cO, GMS.FK2.concatR] at h2 ⊢; exact h2
  · simp only [cF, GMS.FK2.concatR] at h3 ⊢; exact h3

/-! ## Structure of an `F`-excursion -/

lemma fvd_A_window_single (X : Seq) (a : ℤ) : window X a a = reduce [X a] := by
  unfold window Sheffield.segment; simp

lemma fvd_A_window_snoc (X : Seq) {m n : ℤ} (h : m ≤ n) :
    window X m (n + 1) = (window X m n).step (X (n + 1)) := by
  unfold window
  rw [Sheffield.Proved.segment_append X m n (n + 1) (by omega) (by omega),
    show Sheffield.segment X (n + 1) (n + 1) = [X (n + 1)] by unfold Sheffield.segment; simp,
    Sheffield.Proved.reduce_snoc]

lemma fvd_A_exc_aux {X : Seq} {m n : ℤ} {b : Burger} (hb : X m = .burger b)
    (hin : ∀ n', m < n' → n' < n → b ∈ (window X m n').burgers) :
    ∀ k : ℕ, m + k < n → ∃ rest, (window X m (m + k)).burgers = b :: rest ∧
      ∀ o ∈ (window X m (m + k)).orders, o = .ord b.swap := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], ?_, ?_⟩ <;>
    · simp [fvd_A_window_single, hb, reduce, Reduced.step, Reduced.empty]
  | succ k ih =>
    intro hk
    obtain ⟨rest, hr, ho⟩ := ih (by omega)
    have hmem := hin (m + (k + 1 : ℕ)) (by omega) hk
    rw [show m + ((k + 1 : ℕ) : ℤ) = m + k + 1 by push_cast; ring] at hmem ⊢
    rw [fvd_A_window_snoc X (by omega)] at hmem ⊢
    set W := window X m (m + k) with hW
    rcases hx : X (m + k + 1) with c | c | _
    · refine ⟨rest ++ [c], ?_, ?_⟩
      · simp [Reduced.step, hr]
      · simpa [Reduced.step] using ho
    · rw [hx] at hmem
      simp only [Reduced.step, Reduced.fill] at hmem ⊢
      rcases he : extractLast (Demand.ord c).fills W.burgers with _ | ⟨y, s'⟩
      · have hn := Sheffield.Proved.extractLast_none _ _ he b (by rw [hr]; simp)
        have hcb : c = b.swap := by
          cases b <;> cases c <;> simp_all [Demand.fills, Burger.swap]
        refine ⟨rest, hr, ?_⟩
        intro o hoo
        simp only [List.mem_append, List.mem_singleton] at hoo
        rcases hoo with hoo | rfl
        · exact ho o hoo
        · rw [hcb]
      · rw [he] at hmem
        obtain ⟨l1, l2, hl, hs, hP, hnP⟩ := Sheffield.Proved.extractLast_spec _ _ _ _ he
        rw [hr] at hl
        rcases l1 with _ | ⟨z, l1⟩
        · simp only [List.nil_append, List.cons.injEq] at hl hs
          obtain ⟨hby, -⟩ := hl
          subst hby
          rw [hs] at hmem
          have := hnP _ hmem
          rw [hP] at this; cases this
        · simp only [List.cons_append, List.cons.injEq] at hl
          obtain ⟨rfl, -⟩ := hl
          exact ⟨l1 ++ l2, by simp [hs], ho⟩
    · rw [hx] at hmem
      simp only [Reduced.step, Reduced.fill] at hmem ⊢
      rcases he : extractLast Demand.flex.fills W.burgers with _ | ⟨y, s'⟩
      · have := GMS.extractLast_flex_ne_none W.burgers (by rw [hr]; simp)
        exact absurd he this
      · rw [he] at hmem
        obtain ⟨l1, l2, hl, hs, hP, hnP⟩ := Sheffield.Proved.extractLast_spec _ _ _ _ he
        have hl2 : l2 = [] := by
          rcases l2 with _ | ⟨z, l2⟩
          · rfl
          · have := hnP z (by simp); simp [Demand.fills] at this
        subst hl2
        rw [hr] at hl
        rcases l1 with _ | ⟨z, l1⟩
        · simp only [List.nil_append, List.cons.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          simp at hs; subst hs; simp at hmem
        · simp only [List.cons_append, List.cons.injEq] at hl
          obtain ⟨rfl, -⟩ := hl
          exact ⟨l1, by simp [hs], ho⟩

/-- **Structure of an `F`-excursion** (l.1561-1569). -/
theorem fvd_A_exc_struct {X : Seq} {m n : ℤ} (hF : X n = .flex) (hM : IsMatch X m n) :
    ∃ b, X m = .burger b ∧ (window X m n).burgers = [] ∧
      (∀ o ∈ (window X m n).orders, o = .ord b.swap) ∧
      ∀ a, m < a → a ≤ n → (window X a n).burgers = [] := by
  obtain ⟨hmn, b, hb, hnot, hin⟩ := hM
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = m + k + 1 := ⟨(n - m - 1).toNat, by omega⟩
  obtain ⟨rest, hr, ho⟩ := fvd_A_exc_aux hb hin k (by omega)
  have hW : window X m n = (window X m (m + k)).step .flex := by
    rw [hk, fvd_A_window_snoc X (by omega), ← hk, hF]
  have hbur : (window X m n).burgers = [] := by
    rw [hW] at hnot ⊢
    simp only [Reduced.step, Reduced.fill] at hnot ⊢
    rcases he : extractLast Demand.flex.fills (window X m (m + k)).burgers with _ | ⟨y, s'⟩
    · exact absurd he (GMS.extractLast_flex_ne_none _ (by rw [hr]; simp))
    · dsimp only at hnot ⊢
      obtain ⟨l1, l2, hl, hs, hP, hnP⟩ := Sheffield.Proved.extractLast_spec _ _ _ _ he
      have hl2 : l2 = [] := by
        rcases l2 with _ | ⟨z, l2⟩
        · rfl
        · have := hnP z (by simp); simp [Demand.fills] at this
      subst hl2
      rw [hr] at hl
      rcases l1 with _ | ⟨z, l1⟩
      · simp only [List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        simpa using hs
      · simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, -⟩ := hl
        exact absurd (by rw [he, hs]; simp) hnot
  have hord : ∀ o ∈ (window X m n).orders, o = .ord b.swap := by
    rw [hW]
    simp only [Reduced.step, Reduced.fill]
    rcases he : extractLast Demand.flex.fills (window X m (m + k)).burgers with _ | ⟨y, s'⟩
    · exact absurd he (GMS.extractLast_flex_ne_none _ (by rw [hr]; simp))
    · exact ho
  refine ⟨b, hb, hbur, hord, fun a ha han => ?_⟩
  have hsuf := Sheffield.burgers_suffix_reduce_append (Sheffield.segment X m (a - 1)) (Sheffield.segment X a n)
  have e := Sheffield.Proved.segment_append X m (a - 1) n (by omega) (by omega)
  rw [show a - 1 + 1 = a by ring] at e
  rw [← e] at hsuf
  have : (window X m n).burgers = (reduce (Sheffield.segment X m n)).burgers := rfl
  rw [← this, hbur] at hsuf
  exact List.eq_nil_of_suffix_nil hsuf


/-! ## One atom -/

lemma fvd_A_bool_inj {b c : Burger} : fvd_A_bool b = fvd_A_bool c ↔ b = c := by
  cases b <;> cases c <;> simp [fvd_A_bool]

lemma fvd_A_val_ge (Y : Seq) : -1 ≤ (fvd_A_val Y).2 := by
  unfold fvd_A_val fvd_A_valAt
  split
  · simp
  · simp
  · split <;> simp

/-- The reduced word of one atom. -/
theorem fvd_A_atom_counts {Y : Seq} (hOK : fvd_A_OK Y) :
    cF (window Y (-(fvd_A_len Y : ℤ)) (-1)) = 0 ∧ ∀ b : Burger,
      if fvd_A_bool b = (fvd_A_val Y).1 then
        ((fvd_A_val Y).2 = -1 ∧ cB (window Y (-(fvd_A_len Y : ℤ)) (-1)) b = 1 ∧
            cO (window Y (-(fvd_A_len Y : ℤ)) (-1)) b = 0) ∨
          (0 ≤ (fvd_A_val Y).2 ∧ cB (window Y (-(fvd_A_len Y : ℤ)) (-1)) b = 0 ∧
            (cO (window Y (-(fvd_A_len Y : ℤ)) (-1)) b : ℤ) = (fvd_A_val Y).2)
      else cB (window Y (-(fvd_A_len Y : ℤ)) (-1)) b = 0 ∧
        cO (window Y (-(fvd_A_len Y : ℤ)) (-1)) b = 0 := by
  rcases hx : Y (-1) with c | c | _
  · have hl := fvd_A_len_of_ne (X := Y) (by rw [hx]; simp)
    have hv : fvd_A_val Y = (fvd_A_bool c, -1) := by
      unfold fvd_A_val; exact fvd_A_valAt_burger hx
    have hw : window Y (-(fvd_A_len Y : ℤ)) (-1) = ⟨[], [c]⟩ := by
      rw [hl]; push_cast; rw [fvd_A_window_single, hx]; rfl
    rw [hv, hw]
    refine ⟨rfl, fun b => ?_⟩
    simp only [fvd_A_bool_inj]
    split_ifs with hb
    · subst hb; left; simp [cB, cO]
    · simp [cB, cO, Ne.symm hb]
  · have hl := fvd_A_len_of_ne (X := Y) (by rw [hx]; simp)
    have hv : fvd_A_val Y = (fvd_A_bool c, 1) := by
      unfold fvd_A_val; exact fvd_A_valAt_order hx
    have hw : window Y (-(fvd_A_len Y : ℤ)) (-1) = ⟨[.ord c], []⟩ := by
      rw [hl]; push_cast; rw [fvd_A_window_single, hx]; rfl
    rw [hv, hw]
    refine ⟨rfl, fun b => ?_⟩
    simp only [fvd_A_bool_inj]
    split_ifs with hb
    · subst hb; right; simp [cB, cO]
    · simp [cB, cO, Ne.symm hb]
  · have hm := fvd_A_match_len hx hOK
    obtain ⟨b0, hb0, hbur, hord, -⟩ := fvd_A_exc_struct hx hm
    have hv := fvd_A_valAt_flex (j := fvd_A_len Y) hx hb0
    change fvd_A_val Y = _ at hv
    rw [hv]
    set W := window Y (-(fvd_A_len Y : ℤ)) (-1)
    have hcount : ∀ d : Demand, W.orders.count d = if d = .ord b0.swap then W.orders.length else 0 := by
      intro d
      split_ifs with hd
      · subst hd; exact List.count_eq_length.2 fun o ho => (hord o ho).symm
      · exact List.count_eq_zero.2 fun h => hd (hord d h)
    refine ⟨?_, fun b => ?_⟩
    · unfold cF; rw [hcount]; simp
    · have hB : cB W b = 0 := by simp [cB, hbur]
      simp only [fvd_A_bool_inj]
      split_ifs with hb
      · subst hb; right
        refine ⟨by positivity, hB, ?_⟩
        unfold cO; rw [hcount]; simp [Reduced.length, hbur]
      · refine ⟨hB, ?_⟩
        unfold cO; rw [hcount]
        simp only [Demand.ord.injEq]; simp [hb]

/-- Inside an atom, every proper backward prefix has no burgers. -/
lemma fvd_A_atom_inside {Y : Seq} (hOK : fvd_A_OK Y) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < fvd_A_len Y) :
    (window Y (-(i : ℤ)) (-1)).burgers = [] := by
  have hF : Y (-1) = .flex := by
    by_contra hne; rw [fvd_A_len_of_ne hne] at h2; omega
  obtain ⟨_, _, _, _, hin⟩ := fvd_A_exc_struct hF (fvd_A_match_len hF hOK)
  exact hin _ (by omega) (by omega)

/-! ## Running minima -/

/-- `min_{i ≤ n} f i`. -/
def fvd_A_M (f : ℕ → ℤ) (n : ℕ) : ℤ := (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one f

lemma fvd_A_M_le (f : ℕ → ℤ) {i n : ℕ} (h : i ≤ n) : fvd_A_M f n ≤ f i :=
  Finset.inf'_le _ (Finset.mem_range.2 (by omega))

lemma fvd_A_M_succ (f : ℕ → ℤ) (n : ℕ) : fvd_A_M f (n + 1) = min (fvd_A_M f n) (f (n + 1)) := by
  unfold fvd_A_M
  apply le_antisymm
  · exact le_min (Finset.le_inf' _ _ fun i hi => Finset.inf'_le _ (by simp at hi ⊢; omega))
      (Finset.inf'_le _ (by simp))
  · refine Finset.le_inf' _ _ fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (min_le_left _ _).trans (Finset.inf'_le _ (by simp; omega))
    · exact min_le_right _ _

lemma fvd_A_M_zero (f : ℕ → ℤ) : fvd_A_M f 0 = f 0 := by simp [fvd_A_M]

lemma fvd_A_M_exists (f : ℕ → ℤ) (n : ℕ) : ∃ i ≤ n, f i = fvd_A_M f n := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one f
  exact ⟨i, by simp at hi; omega, he.symm⟩

/-- First passage of a downward skip-free walk. -/
lemma fvd_A_first {f : ℕ → ℤ} (hf0 : f 0 = 0) (hst : ∀ n, f n - 1 ≤ f (n + 1)) {h : ℕ}
    (hh : 1 ≤ h) (hex : ∃ n, f n = -h) :
    (∀ i < Nat.find hex, -(h : ℤ) < f i) ∧ (∀ n < Nat.find hex, -(h : ℤ) < fvd_A_M f n) ∧
      fvd_A_M f (Nat.find hex) = -h ∧ 1 ≤ Nat.find hex := by
  have hi : ∀ i < Nat.find hex, -(h : ℤ) < f i := by
    intro i
    induction i with
    | zero => intro _; rw [hf0]; omega
    | succ i ih =>
      intro hlt
      have h1 := ih (by omega)
      have h2 := hst i
      have h3 : f (i + 1) ≠ -h := Nat.find_min hex hlt
      omega
  refine ⟨hi, fun n hn => ?_, ?_, ?_⟩
  · obtain ⟨i, hin, he⟩ := fvd_A_M_exists f n
    rw [← he]; exact hi i (by omega)
  · apply le_antisymm
    · exact (fvd_A_M_le f le_rfl).trans (Nat.find_spec hex).le
    · obtain ⟨i, hin, he⟩ := fvd_A_M_exists f (Nat.find hex)
      rw [← he]
      rcases lt_or_eq_of_le hin with hlt | rfl
      · exact (hi i hlt).le
      · exact (Nat.find_spec hex).ge
  · by_contra h0
    have : Nat.find hex = 0 := by omega
    have hs := Nat.find_spec hex
    rw [this, hf0] at hs; omega

/-! ## The word at atom boundaries -/

/-- `X(-t_n, -1)`, `t_n` the letter length of the first `n` atoms. -/
def fvd_A_W (X : Seq) (n : ℕ) : Reduced := window X (-(fvd_A_time n X : ℤ)) (-1)

lemma fvd_A_Swalk_zero (a : ℕ → Bool × ℤ) (t : Bool) : fvd_Swalk a t 0 = 0 := by
  simp [fvd_Swalk]

lemma fvd_A_Swalk_succ (a : ℕ → Bool × ℤ) (t : Bool) (n : ℕ) :
    fvd_Swalk a t (n + 1) = fvd_Swalk a t n + if (a n).1 = t then (a n).2 else 0 := by
  simp [fvd_Swalk, Finset.sum_range_succ]

lemma fvd_A_Swalk_step (X : Seq) (t : Bool) (n : ℕ) :
    fvd_Swalk (fvd_A_atoms X) t n - 1 ≤ fvd_Swalk (fvd_A_atoms X) t (n + 1) := by
  rw [fvd_A_Swalk_succ]
  have := fvd_A_val_ge (fvd_A_shift^[n] X)
  split_ifs
  · change -1 ≤ (fvd_A_val (fvd_A_shift^[n] X)).2 at this
    unfold fvd_A_atoms; omega
  · omega

lemma fvd_A_W_succ (X : Seq) (n : ℕ) :
    fvd_A_W X (n + 1) = GMS.FK2.concatR
      (window (fvd_A_shift^[n] X) (-(fvd_A_len (fvd_A_shift^[n] X) : ℤ)) (-1)) (fvd_A_W X n) := by
  unfold fvd_A_W
  rw [fvd_A_time_succ', fvd_A_iterate, Sheffield.Proved.VC.window_shiftBy]
  rw [← fvd_A_iterate]
  have hpos := fvd_A_len_pos (fvd_A_shift^[n] X)
  rw [GMS.FK2.window_concatR X (c := -(fvd_A_time n X : ℤ) - 1) (by push_cast; omega) (by omega)]
  congr 2 <;> push_cast <;> omega

/-- **Reduction identity at atom boundaries** (eq. `rw-reflection`). -/
theorem fvd_A_core (X : Seq) (hOK : ∀ n, fvd_A_OKn n X) (n : ℕ) :
    cF (fvd_A_W X n) = 0 ∧ ∀ b : Burger,
      (cB (fvd_A_W X n) b : ℤ) = -fvd_A_M (fvd_Swalk (fvd_A_atoms X) (fvd_A_bool b)) n ∧
      (cO (fvd_A_W X n) b : ℤ) = fvd_Swalk (fvd_A_atoms X) (fvd_A_bool b) n -
        fvd_A_M (fvd_Swalk (fvd_A_atoms X) (fvd_A_bool b)) n := by
  induction n with
  | zero =>
    have : fvd_A_W X 0 = Reduced.empty := by
      simp [fvd_A_W, fvd_A_time, window, Sheffield.segment, reduce]
    rw [this]
    refine ⟨rfl, fun b => ?_⟩
    simp [fvd_A_M_zero, fvd_A_Swalk_zero, cB, cO, Reduced.empty]
  | succ n ih =>
    obtain ⟨hF, hb⟩ := ih
    have hOKn : fvd_A_OK (fvd_A_shift^[n] X) := (fvd_A_OKn_iff (n + 1) X).1 (hOK _) n (by omega)
    obtain ⟨hAF, hA⟩ := fvd_A_atom_counts hOKn
    rw [fvd_A_W_succ]
    refine ⟨(fvd_A_concat_counts _ _ hF .H).2.2.trans hAF, fun b => ?_⟩
    obtain ⟨e1, e2, -⟩ := fvd_A_concat_counts
      (window (fvd_A_shift^[n] X) (-(fvd_A_len (fvd_A_shift^[n] X) : ℤ)) (-1)) _ hF b
    rw [e1, e2]
    obtain ⟨i1, i2⟩ := hb b
    set f := fvd_Swalk (fvd_A_atoms X) (fvd_A_bool b)
    have hM := fvd_A_M_succ f n
    have hS : f (n + 1) = f n + if (fvd_A_atoms X n).1 = fvd_A_bool b then
        (fvd_A_atoms X n).2 else 0 := fvd_A_Swalk_succ _ _ n
    have hle : fvd_A_M f n ≤ f n := fvd_A_M_le f le_rfl
    have hval : fvd_A_atoms X n = fvd_A_val (fvd_A_shift^[n] X) := rfl
    have hAb := hA b
    rw [← hval] at hAb
    set A := window (fvd_A_shift^[n] X) (-(fvd_A_len (fvd_A_shift^[n] X) : ℤ)) (-1)
    set W := fvd_A_W X n
    by_cases ht : fvd_A_bool b = (fvd_A_atoms X n).1
    · rw [if_pos ht] at hAb
      rw [if_pos ht.symm] at hS
      rcases hAb with ⟨hz, hB, hO⟩ | ⟨hz, hB, hO⟩
      · rw [hz] at hS
        rw [hB, hO]
        by_cases ho : 1 ≤ cO W b
        · have : min (fvd_A_M f n) (f (n + 1)) = fvd_A_M f n := min_eq_left (by omega)
          rw [hM, this]; constructor <;> omega
        · have : min (fvd_A_M f n) (f (n + 1)) = f (n + 1) := min_eq_right (by omega)
          rw [hM, this]; constructor <;> omega
      · rw [hB]
        have : min (fvd_A_M f n) (f (n + 1)) = fvd_A_M f n := min_eq_left (by omega)
        rw [hM, this]; constructor <;> omega
    · rw [if_neg ht] at hAb
      rw [if_neg (Ne.symm ht)] at hS
      obtain ⟨hB, hO⟩ := hAb
      rw [hB, hO]
      have : min (fvd_A_M f n) (f (n + 1)) = fvd_A_M f n := min_eq_left (by omega)
      rw [hM, this]; constructor <;> omega

/-- No burger record inside an atom. -/
theorem fvd_A_inside (X : Seq) (hOK : ∀ n, fvd_A_OKn n X) {n j : ℕ} (h1 : fvd_A_time n X ≤ j)
    (h2 : j < fvd_A_time (n + 1) X) :
    (window X (-(j : ℤ)) (-1)).burgers = (fvd_A_W X n).burgers := by
  rcases eq_or_lt_of_le h1 with he | hlt
  · rw [← he]; rfl
  have hOKn : fvd_A_OK (fvd_A_shift^[n] X) := (fvd_A_OKn_iff (n + 1) X).1 (hOK _) n (by omega)
  rw [fvd_A_time_succ'] at h2
  have hin := fvd_A_atom_inside hOKn (i := j - fvd_A_time n X) (by omega) (by omega)
  rw [fvd_A_iterate, Sheffield.Proved.VC.window_shiftBy] at hin
  have e1 : -((j - fvd_A_time n X : ℕ) : ℤ) + -(fvd_A_time n X : ℤ) = -(j : ℤ) := by
    push_cast [Nat.cast_sub h1]; ring
  rw [e1] at hin
  unfold fvd_A_W window
  rw [Sheffield.Proved.segment_append X (-(j : ℤ)) (-1 + -(fvd_A_time n X : ℤ)) (-1)
    (by omega) (by omega)]
  rw [GMS.reduce_append_noBurgers hin]
  congr 2; ring

lemma fvd_A_index (X : Seq) (j : ℕ) : ∃ n, fvd_A_time n X ≤ j ∧ j < fvd_A_time (n + 1) X := by
  have hex : ∃ n, j < fvd_A_time (n + 1) X := ⟨j, by have := fvd_A_time_ge X (j + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | n
  · simp [fvd_A_time]
  · have := Nat.find_min hex (show n < Nat.find hex by omega)
    omega

/-- `N_b(X(-j,-1)) = -min_{i ≤ n} S^b_i`, `n` the atom containing time `j`. -/
lemma fvd_A_Nb (X : Seq) (hOK : ∀ n, fvd_A_OKn n X) (b : Burger) {n j : ℕ}
    (h1 : fvd_A_time n X ≤ j) (h2 : j < fvd_A_time (n + 1) X) :
    (cB (window X (-(j : ℤ)) (-1)) b : ℤ) =
      -fvd_A_M (fvd_Swalk (fvd_A_atoms X) (fvd_A_bool b)) n := by
  rw [← ((fvd_A_core X hOK n).2 b).1]
  unfold cB; rw [fvd_A_inside X hOK h1 h2]

/-- Level `h` of `N_b` is reached iff `S^b` reaches `-h`. -/
lemma fvd_A_exists_iff (X : Seq) (hOK : ∀ n, fvd_A_OKn n X) (b : Burger) {h : ℕ} (hh : 1 ≤ h) :
    (∃ j : ℕ, 1 ≤ j ∧ cB (window X (-(j : ℤ)) (-1)) b = h) ↔
      ∃ n, fvd_Swalk (fvd_A_atoms X) (fvd_A_bool b) n = -h := by
  constructor
  · rintro ⟨j, -, hj⟩
    obtain ⟨n, h1, h2⟩ := fvd_A_index X j
    have := fvd_A_Nb X hOK b h1 h2
    obtain ⟨i, -, hi⟩ := fvd_A_M_exists (fvd_Swalk (fvd_A_atoms X) (fvd_A_bool b)) n
    exact ⟨i, by omega⟩
  · intro hex
    obtain ⟨-, -, hM, hN⟩ := fvd_A_first (fvd_A_Swalk_zero _ _) (fvd_A_Swalk_step X _) hh hex
    refine ⟨fvd_A_time (Nat.find hex) X, ?_, ?_⟩
    · have := fvd_A_time_ge X (Nat.find hex); omega
    · have := fvd_A_Nb X hOK b le_rfl (fvd_A_time_lt X (Nat.find hex))
      omega

/-- The first time `N_b` reaches `h` is the atom boundary `t_N`, `N` the first passage of `S^b`
at `-h`. -/
lemma fvd_A_find_eq (X : Seq) (hOK : ∀ n, fvd_A_OKn n X) (b : Burger) {h : ℕ} (hh : 1 ≤ h)
    (hex : ∃ n, fvd_Swalk (fvd_A_atoms X) (fvd_A_bool b) n = -h)
    (hj : ∃ j : ℕ, 1 ≤ j ∧ cB (window X (-(j : ℤ)) (-1)) b = h) :
    Nat.find hj = fvd_A_time (Nat.find hex) X := by
  obtain ⟨-, hlt, hM, hN⟩ := fvd_A_first (fvd_A_Swalk_zero _ _) (fvd_A_Swalk_step X _) hh hex
  rw [Nat.find_eq_iff]
  refine ⟨⟨?_, ?_⟩, fun j hj' ⟨hj1, hj2⟩ => ?_⟩
  · have := fvd_A_time_ge X (Nat.find hex); omega
  · have := fvd_A_Nb X hOK b le_rfl (fvd_A_time_lt X (Nat.find hex)); omega
  · obtain ⟨n, h1, h2⟩ := fvd_A_index X j
    have hn : n < Nat.find hex := by
      by_contra hc
      have := fvd_A_time_mono X (not_lt.1 hc); omega
    have := fvd_A_Nb X hOK b h1 h2
    have := hlt n hn
    omega

/-! ## The event identities -/

lemma fvd_A_JH_eq (X : Seq) (hOK : ∀ n, fvd_A_OKn n X) {h : ℕ} (hh : 1 ≤ h)
    (hex : ∃ n, fvd_SH (fvd_A_atoms X) n = -h) :
    GMS.FK2.JH X h = fvd_A_time (fvd_hitH (fvd_A_atoms X) h) X := by
  have hj : ∃ j, 1 ≤ j ∧ GMS.FK2.NH X j = h := (fvd_A_exists_iff X hOK .H hh).2 hex
  unfold GMS.FK2.JH fvd_hitH
  rw [dif_pos hj, dif_pos hex]
  exact fvd_A_find_eq X hOK .H hh hex hj

lemma fvd_A_JC_eq (X : Seq) (hOK : ∀ n, fvd_A_OKn n X) {c : ℕ} (hc : 1 ≤ c)
    (hex : ∃ n, fvd_SC (fvd_A_atoms X) n = -c) :
    fvd_JC X c = fvd_A_time (Nat.find hex) X := by
  have hj : ∃ j, 1 ≤ j ∧ GMS.FK2.NC X j = c := (fvd_A_exists_iff X hOK .C hc).2 hex
  unfold fvd_JC
  rw [dif_pos hj]
  exact fvd_A_find_eq X hOK .C hc hex hj

/-- **eq. `rw-reflection`, `O_h` part** (deterministic form). -/
theorem fvd_A_OW_eq (X : Seq) (hOK : ∀ n, fvd_A_OKn n X) {h : ℕ} (hh : 1 ≤ h) :
    (fvd_OW X h : ℤ) = fvd_gapO (fvd_A_atoms X) h := by
  by_cases hex : ∃ n, fvd_SH (fvd_A_atoms X) n = -h
  · unfold fvd_OW
    rw [fvd_A_JH_eq X hOK hh hex]
    exact ((fvd_A_core X hOK _).2 .C).2
  · have hj : ¬ ∃ j, 1 ≤ j ∧ GMS.FK2.NH X j = h := fun hj =>
      hex ((fvd_A_exists_iff X hOK .H hh).1 hj)
    have h0 : GMS.FK2.JH X h = 0 := by unfold GMS.FK2.JH; rw [dif_neg hj]
    have h1 : fvd_hitH (fvd_A_atoms X) h = 0 := by unfold fvd_hitH; rw [dif_neg hex]
    unfold fvd_OW fvd_gapO
    simp only [h0, h1]
    simp [window, Sheffield.segment, reduce, Reduced.empty, cO, fvd_SC, fvd_Swalk]

/-- **eq. `rw-survival`** (deterministic form), given that `N_C` reaches level `c`. -/
theorem fvd_A_race_iff (X : Seq) (hOK : ∀ n, fvd_A_OKn n X) {h c : ℕ} (hh : 1 ≤ h) (hc : 1 ≤ c)
    (hC : ∃ j, 1 ≤ j ∧ GMS.FK2.NC X j = c) :
    X ∈ fvd_raceW h c ↔ fvd_race (fvd_A_atoms X) h c := by
  have hexC : ∃ n, fvd_SC (fvd_A_atoms X) n = -c := (fvd_A_exists_iff X hOK .C hc).1 hC
  have hJC := fvd_A_JC_eq X hOK hc hexC
  have hltC : ∀ i < Nat.find hexC, -(c : ℤ) < fvd_SC (fvd_A_atoms X) i :=
    (fvd_A_first (fvd_A_Swalk_zero _ _) (fvd_A_Swalk_step X false) hc hexC).1
  have hspecC := Nat.find_spec hexC
  constructor
  · rintro ⟨hJH, -, hlt⟩
    have hexH : ∃ n, fvd_SH (fvd_A_atoms X) n = -h := by
      refine (fvd_A_exists_iff X hOK .H hh).1 ?_
      exact GMS.FK2.exists_NH_of_JH hJH
    rw [fvd_A_JH_eq X hOK hh hexH, hJC] at hlt
    have hNN : fvd_hitH (fvd_A_atoms X) h < Nat.find hexC :=
      (fvd_A_time_strictMono X).lt_iff_lt.1 hlt
    have hhit : fvd_hitH (fvd_A_atoms X) h = Nat.find hexH := by unfold fvd_hitH; rw [dif_pos hexH]
    have hltH : ∀ i < Nat.find hexH, -(h : ℤ) < fvd_SH (fvd_A_atoms X) i :=
      (fvd_A_first (fvd_A_Swalk_zero _ _) (fvd_A_Swalk_step X true) hh hexH).1
    rw [hhit] at hNN
    refine ⟨Nat.find hexH, hltH, Nat.find_spec hexH, fun j hj => hltC j (by omega)⟩
  · rintro ⟨n, hb, hn, hcn⟩
    have hexH : ∃ n, fvd_SH (fvd_A_atoms X) n = -h := ⟨n, hn⟩
    have hfind : Nat.find hexH = n :=
      (Nat.find_eq_iff hexH).2 ⟨hn, fun m hm hm' => by have := hb m hm; omega⟩
    have hhit : fvd_hitH (fvd_A_atoms X) h = n := by unfold fvd_hitH; rw [dif_pos hexH, hfind]
    have hn1 : 1 ≤ n := by
      by_contra h0
      have : n = 0 := by omega
      subst this; simp [fvd_SH, fvd_A_Swalk_zero] at hn; omega
    have hnC : n < Nat.find hexC := by
      by_contra hc'
      have := hcn _ (not_lt.1 hc'); omega
    refine ⟨?_, ?_, ?_⟩
    · rw [fvd_A_JH_eq X hOK hh hexH, hhit]; have := fvd_A_time_ge X n; omega
    · rw [hJC]; have := fvd_A_time_ge X (Nat.find hexC); omega
    · rw [fvd_A_JH_eq X hOK hh hexH, hhit, hJC]
      exact fvd_A_time_strictMono X hnC

end FV
