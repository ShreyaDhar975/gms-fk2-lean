import FV.OuterOneAnchor

/-!
# FV §6.2, word level (part 3): Proposition 18 at all left endpoints

Source: `source/finite_volume_proof_reviewed.tex`, l.2045-2050 ("Consequently the same bound
holds simultaneously for all block-boundary left endpoints at raw distance at most `N` from
`t`. The left endpoint may be chosen using the entire word.") and l.2083-2105.

Main result `fvc_one_anchor_endpoint`: for the anchor `s` and either colour `t`,
`P(∃ n, t_n(θ^s X) ≤ N, B(S^t_0, …, S^t_n) > R √N) ≤ ε`, where `t_n` is the raw length of the
first `n` backward atoms of `θ^s X` and `S^t` its `t`-coordinate walk in atom time.

Proof (deterministic part, `fvc_R_end_det`): with `M = min_{r ≤ n} S_r = -m` and `τ` the first
time `S` hits `-m`, every `j ≤ τ` has `k_j < 0` (the walk later reaches a new minimum), so
`B(S_0,…,S_n) = B(S'_0,…,S'_{n-τ})` for the walk `S'_i = S_{τ+i} - S_τ ≥ 0` of the current tree
(`fvc_R_walkB_shift`). The current tree is the first tree of `θ^{-J_m} X`
(`J_m = t_τ`, `fvd_A_JH_eq`), and `J_m < t_n ≤ N`. Hence the event is contained (a.s.) in the
covering set `fvc_R_F` bounded in `FV/OuterOneAnchor.lean`. General anchors follow by shift
invariance, the colour `C` by the colour swap `swapSeq` (which swaps the atom types and preserves
the atom lengths, `fvc_R_atoms_swap`).

Here the anchor is the deterministic index `s`, and the left endpoint `n` is arbitrary (it may
depend on the whole word): the bound is uniform over all `n` with `t_n ≤ N`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)

noncomputable section

namespace FV

/-! ## `B` only sees the current excursion above the running minimum -/

lemma fvc_R_sm_shift (s : ℕ → ℤ) (τ : ℕ) : ∀ m j : ℕ,
    fvc_sm s (τ + j) m = fvc_sm (fun i => s (τ + i) - s τ) j m + s τ := by
  intro m
  induction m with
  | zero => intro j; simp [fvc_sm]
  | succ m ih =>
    intro j
    simp only [fvc_sm]
    rw [show τ + j + 1 = τ + (j + 1) by ring, ih (j + 1), ← min_add_add_right]
    congr 1; ring

lemma fvc_R_walkB_shift (s : ℕ → ℤ) {n τ : ℕ} (hτ : τ ≤ n) (hmin : ∀ r ≤ n, s τ ≤ s r)
    (hbef : ∀ i < τ, s τ < s i) :
    fvc_walkB s n = fvc_walkB (fun i => s (τ + i) - s τ) (n - τ) := by
  set s' : ℕ → ℤ := fun i => s (τ + i) - s τ with hs'
  have hk : ∀ i, fvc_k s n (τ + i + 1) = fvc_k s' (n - τ) (i + 1) := by
    intro i
    unfold fvc_k fvc_sufMin
    rw [show τ + i + 1 = τ + (i + 1) by ring, fvc_R_sm_shift s τ,
      show n - (τ + (i + 1)) = n - τ - (i + 1) by omega,
      show τ + (i + 1) - 1 = τ + i by omega, Nat.add_sub_cancel]
    simp only [hs']; ring
  unfold fvc_walkB
  rw [Finset.sum_filter, Finset.sum_filter, fvc_sum_Icc_eq_range, fvc_sum_Icc_eq_range,
    show n = τ + (n - τ) by omega, Finset.sum_range_add]
  rw [show τ + (n - τ) - τ = n - τ by omega]
  rw [Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show τ + (n - τ) = n by omega, hk i, show τ + i + 1 - 1 = τ + i by omega,
      Nat.add_sub_cancel]
    have e : s' (i + 1) - s' i = s (τ + i + 1) - s (τ + i) := by
      simp only [hs']; rw [show τ + (i + 1) = τ + i + 1 by ring]; ring
    rw [← e]
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [show τ + (n - τ) = n by omega]
    rw [if_neg]
    unfold fvc_k
    have := (fvc_sufMin_spec s (n := n) (j := i + 1) (by omega)).1 τ (by omega) hτ
    have := hbef i hi'
    simp only [Nat.add_sub_cancel]
    omega

lemma fvc_R_walkB_zero (s : ℕ → ℤ) : fvc_walkB s 0 = 0 := by
  simp [fvc_walkB]

/-! ## Atoms after the first `τ` atoms -/

lemma fvc_R_atoms_iter (X : Seq) (τ i : ℕ) :
    fvd_A_atoms (fvd_A_shift^[τ] X) i = fvd_A_atoms X (τ + i) := by
  simp only [fvd_A_atoms, ← Function.iterate_add_apply]
  rw [add_comm]

lemma fvc_R_SH_iter (X : Seq) (τ : ℕ) :
    fvd_SH (fvd_A_atoms (fvd_A_shift^[τ] X)) =
      fun i => fvd_SH (fvd_A_atoms X) (τ + i) - fvd_SH (fvd_A_atoms X) τ := by
  funext i
  simp only [fvd_SH, fvd_Swalk, Finset.sum_range_add, fvc_R_atoms_iter]
  ring

/-- **Deterministic core**: an endpoint with `t_n ≤ N` and `B > x ≥ 0` lies in a tree started
at some `J_m < N` whose `max B` exceeds `x`. -/
theorem fvc_R_end_det {X : Seq} (hOK : ∀ n, fvd_A_OKn n X) {N n : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hn : fvd_A_time n X ≤ N) (hB : x < (fvc_walkB (fvd_SH (fvd_A_atoms X)) n : ℝ)) :
    X ∈ fvc_R_F N x := by
  set s := fvd_SH (fvd_A_atoms X) with hs
  have hs0 : s 0 = 0 := fvd_A_Swalk_zero _ _
  obtain ⟨i0, hi0n, hi0⟩ := fvd_A_M_exists s n
  set M := fvd_A_M s n with hM
  have hM0 : M ≤ 0 := (fvd_A_M_le s (Nat.zero_le n)).trans hs0.le
  set m := M.natAbs with hm
  have hmM : (m : ℤ) = -M := by omega
  obtain ⟨τ, hτn, hsτ, hbef, hJ⟩ : ∃ τ ≤ n, s τ = M ∧ (∀ i < τ, M < s i) ∧
      fvc_J X m = fvd_A_time τ X := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · refine ⟨0, Nat.zero_le _, by omega, fun i hi => absurd hi (by omega), ?_⟩
      rw [h0, fvc_R_J_zero]; rfl
    · have hex : ∃ i, fvd_SH (fvd_A_atoms X) i = -(m : ℤ) := ⟨i0, by rw [← hs, hi0]; omega⟩
      obtain ⟨hlt, -, -, -⟩ := fvd_A_first (f := s) hs0 (fvd_A_Swalk_step X true) hpos hex
      refine ⟨Nat.find hex, (Nat.find_min' hex (show s i0 = -(m : ℤ) by omega)).trans hi0n,
        by have h := Nat.find_spec hex; have : s (Nat.find hex) = -(m : ℤ) := h; omega, fun i hi => by have := hlt i hi; omega, ?_⟩
      rw [fvc_R_J_pos (by omega), fvd_A_JH_eq X hOK hpos hex]
      unfold fvd_hitH; rw [dif_pos hex]
  have hmin : ∀ r ≤ n, s τ ≤ s r := fun r hr => hsτ ▸ fvd_A_M_le s hr
  have hbef' : ∀ i < τ, s τ < s i := fun i hi => hsτ ▸ hbef i hi
  have hW := fvc_R_walkB_shift s hτn hmin hbef'
  have hτlt : τ < n := by
    by_contra hc
    have : τ = n := by omega
    rw [hW, this, Nat.sub_self, fvc_R_walkB_zero] at hB
    push_cast at hB; linarith
  have hJlt : fvc_J X m < N := by
    rw [hJ]; exact lt_of_lt_of_le (fvd_A_time_strictMono X hτlt) hn
  refine fvc_R_F_of hJlt ?_
  rw [hJ, ← fvd_A_iterate]
  refine ⟨n - τ, fun r hr => ?_, ?_⟩
  · rw [fvc_R_SH_iter]
    have := hmin (τ + r) (by omega)
    simp only [← hs]; omega
  · rw [fvc_R_SH_iter, ← hs, ← hW]; exact hB

/-! ## Colour swap -/

lemma fvc_R_len_swap (Y : Seq) : fvd_A_len (swapSeq Y) = fvd_A_len Y := by
  have h1 : (swapSeq Y (-1) = .flex) ↔ (Y (-1) = .flex) := by
    simp only [swapSeq]; cases Y (-1) <;> simp [Sym.swap]
  have h2 : ∀ j : ℕ, IsMatch (swapSeq Y) (-(j : ℤ)) (-1) ↔ IsMatch Y (-(j : ℤ)) (-1) :=
    fun j => Sheffield.Proved.Var.isMatch_swap_iff Y _ _
  unfold fvd_A_len; simp only [h1, h2]

lemma fvc_R_shift_swap (Y : Seq) : fvd_A_shift (swapSeq Y) = swapSeq (fvd_A_shift Y) := by
  funext i; simp only [fvd_A_shift, shiftBy, swapSeq, fvc_R_len_swap]

lemma fvc_R_iter_swap (Y : Seq) (i : ℕ) :
    fvd_A_shift^[i] (swapSeq Y) = swapSeq (fvd_A_shift^[i] Y) := by
  induction i generalizing Y with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fvc_R_shift_swap, ih]

lemma fvc_R_time_swap (n : ℕ) : ∀ Y : Seq, fvd_A_time n (swapSeq Y) = fvd_A_time n Y := by
  induction n with
  | zero => intro Y; rfl
  | succ n ih =>
    intro Y
    show fvd_A_len (swapSeq Y) + fvd_A_time n (fvd_A_shift (swapSeq Y)) =
      fvd_A_len Y + fvd_A_time n (fvd_A_shift Y)
    rw [fvc_R_len_swap, fvc_R_shift_swap, ih]

lemma fvc_R_bool_swap (b : Burger) : fvd_A_bool b.swap = !fvd_A_bool b := by
  cases b <;> rfl

lemma fvc_R_val_swap {Y : Seq} (hOK : fvd_A_OK Y) :
    fvd_A_val (swapSeq Y) = (!(fvd_A_val Y).1, (fvd_A_val Y).2) := by
  rcases hx : Y (-1) with b | b | _
  · have hx' : swapSeq Y (-1) = .burger b.swap := by simp [swapSeq, hx, Sym.swap]
    unfold fvd_A_val; rw [fvd_A_valAt_burger hx, fvd_A_valAt_burger hx', fvc_R_bool_swap]
  · have hx' : swapSeq Y (-1) = .order b.swap := by simp [swapSeq, hx, Sym.swap]
    unfold fvd_A_val; rw [fvd_A_valAt_order hx, fvd_A_valAt_order hx', fvc_R_bool_swap]
  · obtain ⟨b, hb, hv⟩ := fvd_A_val_flex hx hOK
    have hx' : swapSeq Y (-1) = .flex := by simp [swapSeq, hx, Sym.swap]
    have hOK' : fvd_A_OK (swapSeq Y) := fun _ => by
      obtain ⟨j, hj⟩ := hOK hx
      exact ⟨j, (Sheffield.Proved.Var.isMatch_swap_iff _ _ _).2 hj⟩
    obtain ⟨b', hb', hv'⟩ := fvd_A_val_flex hx' hOK'
    rw [fvc_R_len_swap] at hb' hv'
    have hbb : b' = b.swap := by
      simp only [swapSeq, hb, Sym.swap, Sym.burger.injEq] at hb'; exact hb'.symm
    rw [hv', hv, hbb, Sheffield.Proved.Var.window_swap, fvc_R_bool_swap]
    simp [Reduced.length, Sheffield.Proved.Var.swapR]

lemma fvc_R_atoms_swap {Y : Seq} (hOK : ∀ n, fvd_A_OKn n Y) (i : ℕ) :
    fvd_A_atoms (swapSeq Y) i = (!(fvd_A_atoms Y i).1, (fvd_A_atoms Y i).2) := by
  unfold fvd_A_atoms
  rw [fvc_R_iter_swap]
  exact fvc_R_val_swap ((fvd_A_OKn_iff (i + 1) Y).1 (hOK _) i (by omega))

lemma fvc_R_Swalk_swap {Y : Seq} (hOK : ∀ n, fvd_A_OKn n Y) (n : ℕ) :
    fvd_Swalk (fvd_A_atoms (swapSeq Y)) true n = fvd_Swalk (fvd_A_atoms Y) false n := by
  unfold fvd_Swalk
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fvc_R_atoms_swap hOK i]
  cases (fvd_A_atoms Y i).1 <;> simp

/-! ## The endpoint theorem -/

lemma fvc_R_ae_OKn_shift (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ (s : ℤ) (n : ℕ), fvd_A_OKn n (shiftBy s X) := by
  filter_upwards [fvd_A_ae_OK_shift p] with X hX s n
  rw [fvd_A_OKn_iff]
  intro i _
  rw [fvd_A_iterate, fvd_A_shiftBy_shiftBy]; exact hX _

section main
variable (hTree : fvc_StmtTreeMax) (hXi : fvc_StmtXiMean)
  (hSC : GMS.Imported.SheffieldCoupling) (hLC : GMS.Imported.LevelCross)
  (hHJ : GMS.Imported.HitJointLaw) (hNA : GMS.Imported.NormalAttraction)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hTree hXi hSC hLC hHJ hNA hp0 hp1

/-- **Proposition 18, endpoint form**: uniformly over all backward-atom boundaries at raw
distance `≤ N` from the anchor `s`, for both colours. -/
theorem fvc_one_anchor_endpoint : ∀ ε > 0, ∃ R : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ (s : ℤ) (t : Bool),
    mu p {X | ∃ n, fvd_A_time n (shiftBy s X) ≤ N ∧
      R * Real.sqrt N < (fvc_walkB (fvd_Swalk (fvd_A_atoms (shiftBy s X)) t) n : ℝ)}
      ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨R, hR0, hR⟩ := fvc_R_F_bound hSC hLC hHJ hNA hp0 hp1 hTree hXi ε hε
  refine ⟨R, fun N hN s t => ?_⟩
  set F := fvc_R_F N (R * Real.sqrt N) with hFdef
  have hF : MeasurableSet F := fvc_R_F_meas N _
  have hx : 0 ≤ R * Real.sqrt N := by positivity
  have hae := fvc_R_ae_OKn_shift p
  have hmpS := Sheffield.Proved.VC.mp_shiftBy p s
  have hmpW := Sheffield.measurePreserving_swapSeq p
  cases t with
  | true =>
    calc _ ≤ mu p (shiftBy s ⁻¹' F) := by
          refine measure_mono_ae ?_
          filter_upwards [hae] with X hX
          rintro ⟨n, hn, hB⟩
          exact fvc_R_end_det (hX s) hx hn hB
      _ = mu p F := hmpS.measure_preimage hF.nullMeasurableSet
      _ ≤ _ := hR N hN
  | false =>
    have hae' := hmpW.quasiMeasurePreserving.ae hae
    calc _ ≤ mu p (shiftBy s ⁻¹' (swapSeq ⁻¹' F)) := by
          refine measure_mono_ae ?_
          filter_upwards [hae, hae'] with X hX hX'
          rintro ⟨n, hn, hB⟩
          have e : swapSeq (shiftBy s X) = shiftBy s (swapSeq X) := rfl
          show swapSeq (shiftBy s X) ∈ F
          refine fvc_R_end_det (n := n) (fun k => e ▸ hX' s k) hx ?_ ?_
          · rw [fvc_R_time_swap]; exact hn
          · rw [show fvd_SH (fvd_A_atoms (swapSeq (shiftBy s X))) =
                fvd_Swalk (fvd_A_atoms (shiftBy s X)) false from
                funext fun k => fvc_R_Swalk_swap (hX s) k]
            exact hB
      _ = mu p (swapSeq ⁻¹' F) :=
          hmpS.measure_preimage (hmpW.measurable hF).nullMeasurableSet
      _ = mu p F := hmpW.measure_preimage hF.nullMeasurableSet
      _ ≤ _ := hR N hN

end main

end FV
