import NR15.Tier.LfEnvelope
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw
open Matrix Finset Module Skew Substitute Substitute.Pool Cofactor NR53.Wedge.Recover
open NR53.Recovery NR53.Recovery.Deck
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V] {x : Deck}
  {N j k : ℕ} {b : Bool} {f : V × Bool → ℕ} {μ : Mem (Body F (Fin N) V)}
  {P : V → IDs → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {g : Bool → Child F IDs} {i : V}
  {p s : V → Fin N → ℤ} {L : V → Set (Fin N)} {D : Grid F}

open NR53.Wedge.Spin.Deferred.Blocks
variable [DecidableEq F] {J : Type*} {X : Type} {T : J → ℝ} {δ : ℝ}
variable {solver : Book.Solver F} {C m W : ℕ} {Q : V → Tagged F (Fin N) (Fin m)}
variable {q : Blocks.Task F} {w : Mem ℝ}

variable {r U v : ℕ} {t : ℝ}

open NR53.Recovery.Upper

def Admitted (δ : ℝ) (solver : Book.Solver F) (C : ℕ) (q : Blocks.Task F) (b : ℝ) :=
  Deck.Limit (board q) true b ∧
    (needed q = true → ∃ w W u, Limit δ solver C q w W u b)

theorem paid_extract {d : J → Blocks.Task F}
    (e : 0 < δ) (v : ∀ i, Admitted δ solver C (d i) (T i)) :
    Paid F d (fun i => Blocks.extract solver (d i)) T := by
  have b : Budget T := fun i => (v i).1.one
  have u : Paid F d d T := .input
  have count := u.fst.fst.seq (paid_deck (fun i => (d i).1.1) (fun i => (v i).1))
  have names := count.seq (Deck.paid_heads _ (fun i => (v i).1))
  have test : Paid F d (fun i => needed (d i)) T :=
    names.fst.thenFixed ((Fixed.num 0).lt Fixed.var) b
  unfold Blocks.extract
  refine Paid.choose b test ?_ ?_
  · let I := {i // needed (d i) = true}
    choose w W u h using fun i : I => (v i.val).2 i.property
    exact paid e h
  exact (Fixed.bit false).empty.paid _ (fun i => b i.val)

namespace Stored
variable (a : Stored δ W q w h L p s Q A)
include a

theorem measure (j : Scope q w h r U v t) :
    Space q (own (9/4+δ) r U v) := by
  have b : (board q).1 ≤ U+2 := by
    have d : (board q).1 = N+N := a.positions.dim
    have := j.width
    omega
  obtain ⟨lim,area⟩ := light_survey (a.size j) b (9/4+δ) v
  have f := Fintype.card_le_of_injective h a.positions.inj
  rw [Fintype.card_fin] at f
  exact ⟨lim,area,(a.size j).mask j.names _ _,
    ((a.positions.slots a.outside true).le.trans f).trans_eq a.positions.length.symm⟩

set_option maxHeartbeats 1200000 in
theorem account (j : Scope q w h r U v t) (e : Book.Double.Solves δ solver C)
    (d : 0 < δ) (x : FitsArea Q L) :
    let o := Blocks.extract solver q
    (∃ y, Every Q Set.univ (chosen m o) y ∧ vac (A.C y) ≠ 0) ∧
    Admitted δ solver C q (charge δ r U v W N (chosen m o).card t) := by
  have k : 2 < 9/4+δ := by linarith
  have b := a.measure j
  have l := b.limit true
  have f (u : ℕ) : Deck.Limit (board q) true (charge δ r U v W N u t) := by
    have p := (sum_nonneg (fun i _ => le_max_left 0 (w (h i).val))).trans j.time
    have m := mul_nonneg (mul_nonneg (unitFee_nn k) (Nat.cast_nonneg W))
      (excess_nn ((9/4+δ)-1) u)
    have s := l.one
    have factor : 1 ≤ Batch.load (9/4+δ) := le_add_of_nonneg_right
      (mul_nonneg (zero_le_two.trans (Batch.factor_low k)) (by positivity))
    have T : own (9/4+δ) r U v ≤ charge δ r U v W N u t := by
      apply (le_mul_of_one_le_left (zero_le_one.trans s) factor).trans
      rw [own,← mul_assoc,← unitFee,charge]
      unfold stake
      linarith only [m,p,Nat.cast_nonneg (α:=ℝ) N]
    exact ⟨l.one.trans T,l.size.trans T,l.count.trans T,l.scan.trans T⟩
  unfold Blocks.extract
  split
  · rename_i y
    have n : 0 < (deck q.1.1).n true := of_decide_eq_true y
    rw [a.positions.slots a.outside] at n
    let _ := Fintype.card_pos_iff.mp n
    have z := a.cover_bound e d x
    refine ⟨z.1,f _,fun _ => ⟨w,W,own (9/4+δ) r U v,
      b,a.ready e d,?_,?_⟩⟩
    · apply (a.size j).core k.le _ (Nat.zero_le _)
      change (board q).n true ≤ v+1
      exact ((a.positions.slots a.outside true).le.trans j.roots).trans (by omega)
    rw [own,← mul_assoc,← unitFee,charge]
    apply le_trans _ ((le_add_of_nonneg_right (Nat.cast_nonneg N)).trans
      (le_add_of_nonneg_right zero_le_one))
    exact add_le_add (add_le_add le_rfl (add_le_add
      ((a.positions.charges w true).trans j.time)
      ((a.positions.charges w false).trans j.time)))
      (mul_le_mul_of_nonneg_left z.2 (mul_nonneg (unitFee_nn k) (Nat.cast_nonneg _)))
  rename_i u
  refine ⟨?_,f _,fun p => (u p).elim⟩
  have n : (Set.univ : Set V) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro i _
    apply u
    unfold needed
    apply decide_eq_true
    rw [board,a.positions.slots a.outside]
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  rw [n,show chosen m Pool.noneChosen = ∅ from Pool.chosen_empty]
  exact ⟨1,.empty,by simp⟩

end Stored
end NR53.Wedge.Spin.Deferred.Thaw

