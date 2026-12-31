import Rank2.OnlineStrips.Group

/-! The noncomputable source plan is hidden before compiling the
whole balanced execution. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

open Frame
variable [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    [Address I] [Address T] [Listing T] [Numbered T] [Ranked T]
    {r : Renovate Y Z e q} {l : Stands A Y e} {y : Bank A I (Line m)}
    {u : Bank A (I ⊕ T) (Line m)}

variable [Listing I]

structure Task (A : Wire) (Y Z : Memory m p) (I T : Type) where
  e : I → Line m
  q : T → Line m
  plan : Renovate Y Z e q
  stands : Stands A Y e
  y : Bank A I (Line m)
  u : Bank A (I ⊕ T) (Line m)

@[noinline,nospecialize] def run (g : Guard (Task A Y Z I T))
    (s : Delivery g.spec.plan g.spec.stands g.spec.y g.spec.u c b)
    (hf : Listing.fee I ≤ 32) (hT : Listing.fee T ≤ 4)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Storage A K) :=
  (s.grouped hf hT).run h x

/-- All code parameters are hidden behind one guarded input. The two
layouts, the ordered pivots, and matrix procedures are runtime fields. -/
def program (g : Guard (Task A Y Z I T))
    (s : Delivery g.spec.plan g.spec.stands g.spec.y g.spec.u c b)
    (hf : Listing.fee I ≤ 32) (hT : Listing.fee T ≤ 4) :
    FF' (g.spec.plan.applyAll g.spec.stands g.spec.y g.spec.u)
      (Group.value (e:=Sum.elim g.spec.e g.spec.q) A) (turns m c+1)
      (Delivery.groupFee m (Fintype.card (I ⊕ T))) where
  run h x := run g s hf hT h x
  ok := fun h _ _ hx => (s.grouped hf hT).ok h hx
  same := fun h v x => (s.grouped hf hT).same h v x

@[macro_inline] def runGroup
    (s : Delivery r l y u c b)
    (hf : Listing.fee I ≤ 32) (hT : Listing.fee T ≤ 4) :
    FF' (r.applyAll l y u) (Group.value (e:=Sum.elim e q) A) (turns m c+1)
      (Delivery.groupFee m (Fintype.card (I ⊕ T))) :=
  Guard.call (P:=fun g : Task A Y Z I T =>
      Delivery g.plan g.stands g.y g.u c b →
      FF' (g.plan.applyAll g.stands g.y g.u)
        (Group.value (e:=Sum.elim g.e g.q) A) (turns m c+1)
        (Delivery.groupFee m (Fintype.card (I ⊕ T))))
    (fun g s => program g s hf hT) ⟨e,q,r,l,y,u⟩ s

end Rank2.OnlineStrips
