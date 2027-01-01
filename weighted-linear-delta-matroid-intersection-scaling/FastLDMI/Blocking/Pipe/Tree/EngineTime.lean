import FastLDMI.Blocking.Pipe.Tree.Install

/-! The drawing pass includes all array allocations, masks and list operations. -/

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

theorem maskCost (axis : Axis (Fin N)) (X : Group N K) (z : Physical N K) (t : ℕ) :
    stepWork axis X z t ≤ t+(X.draw z).cost+220+20*N := by
  have o := writeSet_time (Coordinates.order axis X.site.zone)
  rw [Coordinates.length_order] at o
  have z₀ : X.site.zone.card ≤ N := by simpa using card_le_univ X.site.zone
  have h : (writeSet (Coordinates.order axis X.site.zone)).value = X.site.zone := by
    rw [writeSet_value]
    ext;simp [Coordinates.mem_order]
  simp only [stepWork,equip,h]
  cases X with
  | mk site e i => cases site;simp only at o z₀;scalar_charges

theorem engineTime (axis : Axis (Fin N)) (a : Arrayed z₀ A p q)
    (f : X.Suits g A k) (s : X.Support p) (r : p ≤ X.base) (e : X.bound ≤ N) (n : q ≤ N)
    (d : t ≤ TF.prep (DNS.budget k) k * X.size^2) :
    stepWork axis X z₀ t ≤ engineCost k * (N+1) * X.size := by
  have x := (draw_spec a f s r e n).2.2
  have h : X.size ≤ N+1 := by unfold Group.bound at e;omega
  have y : N+1 ≤ (N+1)*X.size :=
    Nat.le_mul_of_pos_right _ (by unfold Group.size;omega)
  have l := Nat.mul_le_mul_left (TF.prep (DNS.budget k) k) (Nat.mul_le_mul_right X.size h)
  rw [pow_two] at d
  have b := maskCost axis X z₀ t
  unfold engineCost
  ring_nf at d l y x ⊢
  omega

end
end FastLDMI.Blocking.Tree
