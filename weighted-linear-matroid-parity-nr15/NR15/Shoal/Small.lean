import NR15.Shoal.Source

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]

theorem pair (q : Roots (Recording.label τ) u.owner X.color u.price u.pile u.matrix M)
    (a : (u.pile (u.owner i)).1 = 0) : #(cell u i).toFinset ≤ 2 := by
  have b := (q.valid (u.owner i)).head.mp a
  have w : ∀ j ∈ cell u i, Recording.label τ j = Recording.label τ (u.owner i) := by
    have t := q.trees (u.owner i) (q.fixed i)
    cases t with
    | leaf _ h => exact fun j e => (h j).mp e
    | node g _ _ e => exact ((Nat.ne_of_gt (e.exists_at _ g)) b).elim
  let a₀ := τ.name (u.owner i)
  have r : (cell u i).toFinset ⊆ ({τ.fst a₀,τ.snd a₀} : Finset (Fin n)) := by
    intro j h
    have g := congrArg τ.name (w j (Set.mem_toFinset.mp h))
    simp only [Recording.label,Reprice.Task.right] at g
    simpa only [mem_insert,mem_singleton] using τ.pairs j g
  exact (card_le_card r).trans (by simpa using (card_insert_le (τ.fst a₀) ({τ.snd a₀} : Finset (Fin n))))

structure Sizes (P : Mouth.Scale) (W H : ℕ) : Prop where
  wide : 2 ≤ W
  high : 2 ≤ H
  rows : 0 < P.1.1
  cols : 0 < P.1.2
  space : P.2.2 ≤ 2*P.1.2*W
  height : P.2.2 ≤ P.1.1*H

def Bounded (P : Mouth.Scale) (u : Bank.Old F n) (D : Set (Fin n)) (W H : ℕ) :=
  ∀ i ∈ D, #(cell u i).toFinset ≤ W ∧ #((cell u i).toFinset.filter
    fun j => j.val < P.2.1) ≤ H

theorem Sizes.bounds (g : Sizes X.scale W H)
    (r : X.State u) (v : X.root = Recording.label τ)
    (f : finished X u) : Bounded X.scale u X.hit W H := by
  obtain ⟨M,r,_⟩ := r.forest
  intro i a
  by_cases h : (u.pile (u.owner i)).1 = 0
  · rw [v] at r
    have e := pair (X:=X) r h
    exact ⟨e.trans g.wide,(card_filter_le _ _).trans (e.trans g.high)⟩
  have e : Mouth.mass X.scale (cell u i) ≤ X.scale.2.2 := by
    exact le_of_not_gt fun m => f i ⟨a,Nat.pos_of_ne_zero h,m⟩
  rw [Mouth.measure] at e
  refine ⟨Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (by norm_num : 0 < 2) g.cols),
    Nat.le_of_mul_le_mul_left ?_ g.rows⟩
  · exact (Nat.le_add_left _ _).trans (e.trans g.space)
  exact (Nat.le_add_right _ _).trans (e.trans g.height)


end NR15.Shoal
