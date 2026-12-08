import FV.ShieldDefs

/-!
# FV §5.1: the backward atom decomposition (definitions and basic lemmas)

Source: `source/finite_volume_proof_reviewed.tex`, l.1546-1590.

Reading `X_{-1}, X_{-2}, …`: an ordinary letter is an atom; an `F` is read back through its
matching burger, and the whole `F`-excursion is one atom.

* `fvd_A_len X`: the length of the first atom (`φ(-1) = -len` if `X_{-1} = F`; junk `1` if that
  `F` is unmatched, a null event).
* `fvd_A_val X`: its (type, increment): `H ↦ (true,-1)`, `h ↦ (true,1)`, `C ↦ (false,-1)`,
  `c ↦ (false,1)`, and an `F`-excursion whose matched burger is `b` gets type `b.swap` (true =
  `H`, so a cheeseburger-type excursion is an `H`-atom) and increment its reduced length.
* `fvd_A_shift X = θ^{-len} X`, `fvd_A_atoms X n = fvd_A_val (shift^[n] X)`, and
  `fvd_A_time n X` the letter length of the first `n` atoms.
* `fvd_A_OK X`: the first atom is well defined (`X_{-1} ≠ F`, or it is matched).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA
open scoped Classical ENNReal

noncomputable section

namespace FV

open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ## Definitions -/

/-- Length of the first backward atom. -/
def fvd_A_len (X : Seq) : ℕ :=
  if h : X (-1) = .flex ∧ ∃ j : ℕ, IsMatch X (-(j : ℤ)) (-1) then Nat.find h.2 else 1

/-- `H ↦ true`, `C ↦ false`. -/
def fvd_A_bool : Burger → Bool
  | .H => true
  | .C => false

/-- The value of an atom of length `j` (the actual first atom is `fvd_A_valAt (fvd_A_len X)`). -/
def fvd_A_valAt (j : ℕ) (X : Seq) : Bool × ℤ :=
  match X (-1) with
  | .burger b => (fvd_A_bool b, -1)
  | .order b => (fvd_A_bool b, 1)
  | .flex =>
    match X (-(j : ℤ)) with
    | .burger b => (fvd_A_bool b.swap, ((window X (-(j : ℤ)) (-1)).length : ℤ))
    | _ => (true, 0)

/-- (type, increment) of the first backward atom. -/
def fvd_A_val (X : Seq) : Bool × ℤ := fvd_A_valAt (fvd_A_len X) X

/-- Restart after the first atom: `(θ^{-len} X)(n) = X(n - len)`. -/
def fvd_A_shift (X : Seq) : Seq := shiftBy (-(fvd_A_len X : ℤ)) X

/-- **The backward atom decomposition**: the `n`-th atom (0-indexed). -/
def fvd_A_atoms (X : Seq) (n : ℕ) : Bool × ℤ := fvd_A_val (fvd_A_shift^[n] X)

/-- Letter length of the first `n` atoms. -/
def fvd_A_time : ℕ → Seq → ℕ
  | 0, _ => 0
  | n + 1, X => fvd_A_len X + fvd_A_time n (fvd_A_shift X)

/-- The first atom is well defined. -/
def fvd_A_OK (X : Seq) : Prop := X (-1) = .flex → ∃ j : ℕ, IsMatch X (-(j : ℤ)) (-1)

/-- The first `n` atoms are well defined. -/
def fvd_A_OKn : ℕ → Seq → Prop
  | 0, _ => True
  | n + 1, X => fvd_A_OK X ∧ fvd_A_OKn n (fvd_A_shift X)

/-! ## Basic lemmas -/

lemma fvd_A_shiftBy_shiftBy (a b : ℤ) (X : Seq) : shiftBy a (shiftBy b X) = shiftBy (a + b) X := by
  funext n; simp only [shiftBy]; congr 1; ring

lemma fvd_A_len_pos (X : Seq) : 1 ≤ fvd_A_len X := by
  unfold fvd_A_len
  split_ifs with h
  · by_contra h0
    push Not at h0
    have := Nat.find_spec h.2
    rw [show Nat.find h.2 = 0 by omega] at this
    exact absurd this.1 (by simp)
  · exact le_rfl

lemma fvd_A_len_of_ne {X : Seq} (h : X (-1) ≠ .flex) : fvd_A_len X = 1 := by
  unfold fvd_A_len; rw [dif_neg (fun h' => h h'.1)]

lemma fvd_A_len_eq_of_match {X : Seq} (hF : X (-1) = .flex) {j : ℕ}
    (h : IsMatch X (-(j : ℤ)) (-1)) : fvd_A_len X = j := by
  have hex : X (-1) = .flex ∧ ∃ j : ℕ, IsMatch X (-(j : ℤ)) (-1) := ⟨hF, j, h⟩
  unfold fvd_A_len; rw [dif_pos hex]
  have := Sheffield.Proved.AM.isMatch_inj X (Nat.find_spec hex.2) h
  omega

lemma fvd_A_match_len {X : Seq} (hF : X (-1) = .flex) (hOK : fvd_A_OK X) :
    IsMatch X (-(fvd_A_len X : ℤ)) (-1) := by
  obtain ⟨j, hj⟩ := hOK hF
  rw [fvd_A_len_eq_of_match hF hj]; exact hj

lemma fvd_A_iterate (n : ℕ) (X : Seq) :
    fvd_A_shift^[n] X = shiftBy (-(fvd_A_time n X : ℤ)) X := by
  induction n generalizing X with
  | zero => funext i; simp [shiftBy, fvd_A_time]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, fvd_A_shift, fvd_A_shiftBy_shiftBy]
    congr 1
    simp only [fvd_A_time, fvd_A_shift]; push_cast; ring

lemma fvd_A_time_succ' (n : ℕ) (X : Seq) :
    fvd_A_time (n + 1) X = fvd_A_time n X + fvd_A_len (fvd_A_shift^[n] X) := by
  induction n generalizing X with
  | zero => simp [fvd_A_time]
  | succ n ih =>
    rw [fvd_A_time, ih, Function.iterate_succ_apply, fvd_A_time]; ring

lemma fvd_A_time_lt (X : Seq) (n : ℕ) : fvd_A_time n X < fvd_A_time (n + 1) X := by
  rw [fvd_A_time_succ']; have := fvd_A_len_pos (fvd_A_shift^[n] X); omega

lemma fvd_A_time_ge (X : Seq) (n : ℕ) : n ≤ fvd_A_time n X := by
  induction n with
  | zero => simp [fvd_A_time]
  | succ n ih => have := fvd_A_time_lt X n; omega

lemma fvd_A_time_strictMono (X : Seq) : StrictMono (fun n => fvd_A_time n X) :=
  strictMono_nat_of_lt_succ (fvd_A_time_lt X)

lemma fvd_A_time_mono (X : Seq) {m n : ℕ} (h : m ≤ n) : fvd_A_time m X ≤ fvd_A_time n X :=
  (fvd_A_time_strictMono X).monotone h

lemma fvd_A_atoms_succ (X : Seq) (n : ℕ) :
    fvd_A_atoms X (n + 1) = fvd_A_atoms (fvd_A_shift X) n := by
  simp only [fvd_A_atoms, Function.iterate_succ_apply]

lemma fvd_A_atoms_zero (X : Seq) : fvd_A_atoms X 0 = fvd_A_val X := rfl

lemma fvd_A_OKn_iff (n : ℕ) (X : Seq) : fvd_A_OKn n X ↔ ∀ i < n, fvd_A_OK (fvd_A_shift^[i] X) := by
  induction n generalizing X with
  | zero => simp [fvd_A_OKn]
  | succ n ih =>
    simp only [fvd_A_OKn, ih]
    constructor
    · rintro ⟨h0, h⟩ i hi
      rcases i with _ | i
      · exact h0
      · rw [Function.iterate_succ_apply]; exact h i (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun i hi => by
        have := h (i + 1) (by omega); rwa [Function.iterate_succ_apply] at this⟩

/-! ## Locality -/

lemma fvd_A_valAt_congr {j : ℕ} {X X' : Seq}
    (h : ∀ i ∈ insert (-1 : ℤ) (Finset.Icc (-(j : ℤ)) 0), X i = X' i) :
    fvd_A_valAt j X = fvd_A_valAt j X' := by
  have h1 : X (-1) = X' (-1) := h _ (Finset.mem_insert_self _ _)
  have h2 : X (-(j : ℤ)) = X' (-(j : ℤ)) :=
    h _ (Finset.mem_insert_of_mem (by simp only [Finset.mem_Icc]; omega))
  have h3 : window X (-(j : ℤ)) (-1) = window X' (-(j : ℤ)) (-1) :=
    GMS.FK2.window_congr_Icc fun i hi =>
      h i (Finset.mem_insert_of_mem (by simp only [Finset.mem_Icc] at hi ⊢; omega))
  unfold fvd_A_valAt
  rw [h1, h2, h3]

lemma fvd_A_valAt_burger {j : ℕ} {X : Seq} {b : Burger} (h : X (-1) = .burger b) :
    fvd_A_valAt j X = (fvd_A_bool b, -1) := by
  simp [fvd_A_valAt, h]

lemma fvd_A_valAt_order {j : ℕ} {X : Seq} {b : Burger} (h : X (-1) = .order b) :
    fvd_A_valAt j X = (fvd_A_bool b, 1) := by
  simp [fvd_A_valAt, h]

lemma fvd_A_valAt_flex {j : ℕ} {X : Seq} {b : Burger} (h : X (-1) = .flex)
    (hb : X (-(j : ℤ)) = .burger b) :
    fvd_A_valAt j X = (fvd_A_bool b.swap, ((window X (-(j : ℤ)) (-1)).length : ℤ)) := by
  simp [fvd_A_valAt, h, hb]

/-- One-atom congruence: the first atom only depends on its own letters. -/
lemma fvd_A_congr1 {X X' : Seq} {j : ℕ} (hOK : fvd_A_OK X) (hj : fvd_A_len X = j)
    (h : ∀ i ∈ Finset.Icc (-(j : ℤ)) (-1), X i = X' i) :
    fvd_A_OK X' ∧ fvd_A_len X' = j ∧ fvd_A_val X' = fvd_A_val X := by
  have hj1 : 1 ≤ j := hj ▸ fvd_A_len_pos X
  have h1 : X (-1) = X' (-1) := h _ (by simp only [Finset.mem_Icc]; omega)
  by_cases hF : X (-1) = .flex
  · have hm := fvd_A_match_len hF hOK
    rw [hj] at hm
    have hm' : IsMatch X' (-(j : ℤ)) (-1) :=
      (Sheffield.isMatch_congr (fun k hk1 hk2 => h k (by simp only [Finset.mem_Icc]; omega))).1 hm
    have hF' : X' (-1) = .flex := h1 ▸ hF
    have hlen' := fvd_A_len_eq_of_match hF' hm'
    refine ⟨fun _ => ⟨j, hm'⟩, hlen', ?_⟩
    unfold fvd_A_val
    rw [hlen', hj]
    have hjm : 2 ≤ j := by have := hm.1; omega
    unfold fvd_A_valAt
    rw [← h1, hF, h (-(j : ℤ)) (by simp only [Finset.mem_Icc]; omega),
      GMS.FK2.window_congr_Icc (X' := X') (fun i hi => h i hi)]
  · have hF' : X' (-1) ≠ .flex := h1 ▸ hF
    have e1 := fvd_A_len_of_ne hF
    have e2 := fvd_A_len_of_ne hF'
    refine ⟨fun h' => absurd h' hF', by omega, ?_⟩
    unfold fvd_A_val
    rw [e1, e2]
    rcases hx : X (-1) with b | b | _
    · rw [fvd_A_valAt_burger hx, fvd_A_valAt_burger (h1 ▸ hx)]
    · rw [fvd_A_valAt_order hx, fvd_A_valAt_order (h1 ▸ hx)]
    · exact absurd hx hF

/-- Congruence for the first `n` atoms. -/
lemma fvd_A_congr {n : ℕ} : ∀ {X X' : Seq} {L : ℕ}, fvd_A_OKn n X → fvd_A_time n X = L →
    (∀ i ∈ Finset.Icc (-(L : ℤ)) (-1), X i = X' i) →
    fvd_A_OKn n X' ∧ fvd_A_time n X' = L ∧ ∀ i < n, fvd_A_atoms X' i = fvd_A_atoms X i := by
  induction n with
  | zero =>
    intro X X' L _ hL _
    exact ⟨trivial, by simp [fvd_A_time] at hL ⊢; exact hL, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    intro X X' L hOK hL h
    obtain ⟨hOK0, hOKn⟩ := hOK
    set j := fvd_A_len X with hj
    have hLj : fvd_A_time (n + 1) X = j + fvd_A_time n (fvd_A_shift X) := rfl
    have hjL : j ≤ L := by omega
    obtain ⟨hOK0', hj', hv'⟩ := fvd_A_congr1 hOK0 hj.symm (fun i hi => h i (by
      simp only [Finset.mem_Icc] at hi ⊢; omega))
    have hsh : ∀ i ∈ Finset.Icc (-((L - j : ℕ) : ℤ)) (-1),
        fvd_A_shift X i = fvd_A_shift X' i := by
      intro i hi
      simp only [fvd_A_shift, shiftBy, hj', ← hj]
      apply h
      simp only [Finset.mem_Icc] at hi ⊢; omega
    obtain ⟨h1, h2, h3⟩ := ih hOKn (show fvd_A_time n (fvd_A_shift X) = L - j by omega) hsh
    refine ⟨⟨hOK0', h1⟩, ?_, ?_⟩
    · show fvd_A_len X' + fvd_A_time n (fvd_A_shift X') = L
      omega
    · intro i hi
      rcases i with _ | i
      · simp only [fvd_A_atoms_zero]; exact hv'
      · rw [fvd_A_atoms_succ, fvd_A_atoms_succ]; exact h3 i (by omega)

/-! ## Measurability -/

lemma fvd_A_measurable_of_dep {β : Type*} [MeasurableSpace β] {f : Seq → β} (T : Finset ℤ)
    (hf : ∀ X X', (∀ i ∈ T, X i = X' i) → f X = f X') : Measurable f := by
  have : f = (fun v => f (Sheffield.Proved.IS.extT T v)) ∘ Sheffield.Proved.IS.proj T :=
    funext fun X => hf _ _ (fun i hi => (Sheffield.Proved.IS.proj_extT T X i hi).symm)
  rw [this]
  exact (measurable_of_countable _).comp (Sheffield.Proved.IS.measurable_proj T)

lemma fvd_A_measurableSet_match (j : ℕ) :
    MeasurableSet {X : Seq | X (-1) = .flex ∧ IsMatch X (-(j : ℤ)) (-1)} := by
  refine DepOn.measurableSet (T := Finset.Icc (-(j : ℤ)) (-1)) ?_
  intro X X' h
  by_cases hj : 1 ≤ j
  · have h1 : X (-1) = X' (-1) := h _ (by simp only [Finset.mem_Icc]; omega)
    simp only [Set.mem_ofPred_eq, h1]
    rw [Sheffield.isMatch_congr (fun k hk1 hk2 => h k (by simp only [Finset.mem_Icc]; omega))]
  · have : ∀ Y : Seq, ¬ IsMatch Y (-(j : ℤ)) (-1) := fun Y hY => by have := hY.1; omega
    simp [this]

lemma fvd_A_measurable_len : Measurable fvd_A_len := by
  refine measurable_to_countable' fun j => ?_
  have hset : fvd_A_len ⁻¹' {j} =
      if j = 1 then ({X : Seq | X (-1) = .flex ∧ ∃ j' : ℕ, IsMatch X (-(j' : ℤ)) (-1)})ᶜ
      else {X : Seq | X (-1) = .flex ∧ IsMatch X (-(j : ℤ)) (-1)} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with hj1
    · subst hj1
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor
      · intro hl ⟨hF, j', hj'⟩
        rw [fvd_A_len_eq_of_match hF hj'] at hl
        subst hl; have := hj'.1; omega
      · intro hn; unfold fvd_A_len; rw [dif_neg hn]
    · simp only [Set.mem_ofPred_eq]
      constructor
      · intro hl
        by_cases hF : X (-1) = .flex ∧ ∃ j : ℕ, IsMatch X (-(j : ℤ)) (-1)
        · refine ⟨hF.1, ?_⟩
          have := fvd_A_match_len hF.1 (fun _ => hF.2)
          rwa [hl] at this
        · unfold fvd_A_len at hl; rw [dif_neg hF] at hl; omega
      · rintro ⟨hF, hm⟩; exact fvd_A_len_eq_of_match hF hm
  rw [hset]
  split_ifs
  · refine MeasurableSet.compl ?_
    have : {X : Seq | X (-1) = .flex ∧ ∃ j' : ℕ, IsMatch X (-(j' : ℤ)) (-1)} =
        ⋃ j' : ℕ, {X : Seq | X (-1) = .flex ∧ IsMatch X (-(j' : ℤ)) (-1)} := by
      ext X; simp
    rw [this]; exact MeasurableSet.iUnion fun j' => fvd_A_measurableSet_match j'
  · exact fvd_A_measurableSet_match j

lemma fvd_A_measurable_valAt (j : ℕ) : Measurable (fvd_A_valAt j) :=
  fvd_A_measurable_of_dep _ fun _ _ h => fvd_A_valAt_congr h

lemma fvd_A_measurable_val : Measurable fvd_A_val := by
  have : fvd_A_val = (fun q : Seq × ℕ => fvd_A_valAt q.2 q.1) ∘ (fun X => (X, fvd_A_len X)) := rfl
  rw [this]
  exact (measurable_from_prod_countable_left fun j => fvd_A_measurable_valAt j).comp
    (measurable_id.prodMk fvd_A_measurable_len)

lemma fvd_A_measurable_shiftBy (s : ℤ) : Measurable (shiftBy s) :=
  measurable_pi_iff.2 (fun n => measurable_pi_apply (n + s))

lemma fvd_A_measurable_shift : Measurable fvd_A_shift := by
  have : fvd_A_shift = (fun q : Seq × ℕ => shiftBy (-(q.2 : ℤ)) q.1) ∘
      (fun X => (X, fvd_A_len X)) := rfl
  rw [this]
  have hp : Measurable (fun X : Seq => (X, fvd_A_len X)) :=
    measurable_id.prodMk fvd_A_measurable_len
  exact (measurable_from_prod_countable_left (f := fun q : Seq × ℕ => shiftBy (-(q.2 : ℤ)) q.1)
    fun j => fvd_A_measurable_shiftBy (-(j : ℤ))).comp hp

lemma fvd_A_measurable_atoms_n (n : ℕ) : Measurable (fun X => fvd_A_atoms X n) :=
  fvd_A_measurable_val.comp (fvd_A_measurable_shift.iterate n)

/-- `fvd_A_atoms` is measurable. -/
theorem fvd_A_measurable_atoms : Measurable fvd_A_atoms :=
  measurable_pi_iff.2 fvd_A_measurable_atoms_n

end FV
