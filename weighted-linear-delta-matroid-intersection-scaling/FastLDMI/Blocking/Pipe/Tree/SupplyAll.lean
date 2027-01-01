import FastLDMI.Blocking.Pipe.Tree.SupplyStep

/-! Termination, correctness and total engine construction cost. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

theorem supply (axis : Axis (Fin N)) (y : N ≤ 2^k) (z : Alt B)
    (a : Arrayed z₀ A p q) (m : p ≤ b) (u : q ≤ N)
    (s : Below p S) (r : b+S.card ≤ N)
    (f : Arms.Clean g A S) (i : March g A S D ∅) (v : Arms.Agree A B S) :
    ∃ ll z₁ n, Supplied axis g A B k p q b S D z₀ ll z₁ n := by
  induction D generalizing S z₀ b with
  | nil =>
    obtain rfl := i.last
    exact ⟨_,_,_,.nil axis b k g B a⟩
  | cons W D ih =>
    obtain ⟨T,status,union,cross,next⟩ := i.step
    have e : S.card = W.zone.card + T.card := union ▸ card_union_of_disjoint cross.disjoint
    have l : W.zone ⊆ S := union.symm ▸ subset_union_left
    have r₀ : T ⊆ S := union.symm ▸ subset_union_right
    obtain ⟨E,t,first⟩ := found axis y z a m u (s.mono l) (by omega)
      (f.restrict l status.whole) status (v.sub l)
    let X : Group N K := ⟨W,E,b⟩
    have b₀ : X.bound = b + W.zone.card := by rw [Group.bound,first.wear.suits.size]
    have j : Whole g T := (March.cons status union cross (March.nil _)).whole f.whole
    obtain ⟨ll,z₁,n,tail⟩ := ih first.array (b:=X.bound) (by omega) (s.mono r₀)
      (by omega) (f.restrict r₀ j) next (v.sub r₀)
    exact ⟨_,_,_,first.step e m r tail⟩

end
end FastLDMI.Blocking.Tree
