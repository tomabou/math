import FastLDMI.Blocking.Pipe.Tree.LoadFirst

/-! Composition of deployed stacks. -/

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

theorem Founded.step (f : Founded axis g A B k p q z₀ X t)
    (e : S.card = X.site.zone.card+T.card) (j : p ≤ X.base) (r : X.base+S.card ≤ N)
    (u : Supplied axis g A B k p q X.bound T D (X.draw z₀).value ll z₁ m) :
    Supplied axis g A B k p q X.base S (X.site::D) z₀ (X::ll) z₁ (stepWork axis X z₀ t+m) := by
  have h : X.base+S.card = X.bound+T.card := by
    rw [e,Group.bound,f.wear.suits.size,Nat.add_assoc]
  have y : X.bound ≤ N := by omega
  have z : Stock g A B k p (X.draw z₀).value [X] := fun Z n =>
    (List.mem_singleton.mp n).symm ▸ f.wear
  have i := z.extend (.single j le_rfl) y u.extend
  have a : Placed X.base X.bound [X] := .single le_rfl le_rfl
  refine ⟨?_,?_,?_,?_,(draw_keep z₀ f.wear.suits).trans u.extend X.positive.le,
    u.array,i.append u.stock,?_⟩
  · rw [h]
    exact .cons f.run (equip_eq ..) u.load
  · rw [h];exact a.append u.slots
  · simp only [sites,List.map_cons,show ll.map Group.site = D from u.same]
  · rw [mass_cons,u.total,f.wear.suits.size,e]
  · rw [e,← f.wear.suits.size,Nat.mul_add,Nat.add_assoc]
    exact Nat.add_le_add f.time u.time

end
end FastLDMI.Blocking.Tree
