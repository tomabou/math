import Rank2.Forest.BfsObserve

/-! Only snapshots that are images of the deterministic record machine
are installed. The equality guard is a finite-control restriction on
decoded labels. Its proof is used solely for dependent membership fields. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

namespace Device
variable {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {I : Type} {F : Atlas m I} {P : Plan F}

def ticket (y : ListOut m) (v : Fin m) : Ticket m :=
  let t := (y v).1
  ⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩

def advice (y : ListOut m) (v : Fin m) : Advice m :=
  let t := (y v).2
  ⟨t.1,t.2.1,t.2.2⟩

def snapshot (h : P.Legal) (y : ListOut m) (hy : y = expected (sheet h)) :
    Snapshot h where
  names := ticket y
  index := advice y
  exact := by subst y; exact inspected h
  claims := by subst y; exact gathered _ _

noncomputable def route (h : P.Legal) : Select A (Snapshot h) :=
  (readout (sheet h)).bind fun y =>
    if hy : ∀ i, y i = expected (sheet h) i then .label (snapshot h y (funext hy)) else .fail

theorem route_ok (g : Gauge K) (x : A K) (h : P.Legal) :
    Selects g (route h) x (fun _ => True) (charge m) 0 := by
  unfold route
  refine ((readout_ok g x (sheet h)).bind (v := 0) (b := 0) ?_).weaken le_rfl le_rfl
  intro y hy
  rw [dite_eq_left (show ∀ i, y i = expected (sheet h) i from congrFun hy)]
  exact Selects.label trivial

end Device

end Rank2.Forest.Bfs
