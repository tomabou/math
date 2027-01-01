import FastLDMI.Blocking.Pipe.Tree.TerminalColumn

/-! Physical and temporal data for a terminal inspection. -/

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

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

structure Meeting (s : Sheet N) (S : Finset (Fin N)) (ll : List (Group N K))
    (b n p : ℕ) (items : List (Record N K)) (u v : Fin N)
    (g : Fin N → Fin N) (A B : Sq K N) (k q : ℕ) (z : Physical N K)
    (X : Group N K) : Prop where
  visit : Visit s S ll b n items p u v
  ends : Ends g X u v
  clear : Arms.Clean g A (zones (ll++[X]))
  layout : March g A (zones (ll++[X])) (sites ll) {u,v}
  outside : Disjoint S (zones (ll++[X]))
  array : Arrayed z A p q
  stock : Stock g A B k p z ll
  support : Below p {u,v}

theorem meeting (h : Habitat g A B k p q z₀ S (ll++[X]) b) (e : Ends g X u v)
    (z : View s S (ll++[X]) b ((f.post X ⟨ll,u,v,b⟩).columns))
    (y : Agenda g A B k p q S ll (b+2) z₀ f) :
    Meeting s S ll b f.finish.date p f.columns u v g A B k q f.finish.table X := by
  have t : View s S ll b (.ask ⟨ll,u,v,b⟩ :: f.columns) := z.remove h.placed
  have a := h.placed.sublist (List.sublist_append_left ..)
  have m := y.manifest
  have w : Placed p (b+2) ll := y.start.placed
  refine ⟨⟨⟨a,h.physical,(Nat.le_add_right ..).trans y.le,y.finish.le,t,m.ask a y.le u v⟩,
    ⟨w,h.physical,y.le,y.finish.le,t.skip,m⟩⟩,e,h.clean,?_,h.disjoint,
    y.finish.array,y.start.stock.extend w y.start.le y.extend,?_⟩
  · rw [← e.zone];exact pop h.chain
  rw [← e.zone];exact h.top.support

end
end FastLDMI.Blocking.Tree
