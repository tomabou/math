import FastLDMI.Blocking.Pipe.Tier.HandleView

/-! Clock-preserving interpretation of a table action. Composition permits arbitrary intermediate outputs, including row-dependent plans. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K U D : Type} [LinearOrder I] [LinearOrder X]
    {d : Arms.Dag.Order X} {q : Room d} {L H T : Finset I}
    {i j : I} {a b c : X} {n m : ℕ}
    {R S Y Z : Type} {x : I → U} {A : I → I → U}

namespace Translation

variable {f : Translation I U K} {s : Table q I U}

def table (f : Translation I U K) (s : Table q I U) : Table q I K :=
  ⟨s.pad,s.names,s.used,fun a => f.row (s.val a),s.mask⟩

def output (f : Translation I U K) (a : R → S) (r : Result (Table q I U × R)) :=
  MM.Result.mk (f.table r.value.1,a r.value.2) r.cost

def Checks (f : Translation I U K) (a : R → S)
    (r : Result (Table q I U × R)) (x : Result (Table q I K × S)) := x = f.output a r

variable {α : R → S} {β : Y → Z} {r : Result (Table q I U × R)}
    {t : Result (Table q I K × S)}

theorem Checks.chain {g : R → Op q I U Y} {j : S → Op q I K Z}
    (v : f.Checks α r t)
    (w : ∀ p s, f.Checks β (g p s) (j (α p) (f.table s))) :
    f.Checks β (Wire.chain r g) (Wire.chain t j) := by
  unfold Checks at *
  rw [v]
  simp only [Wire.chain,output,w]

theorem Checks.dispatch (v : f.Checks α r t) :
    f.Checks α (Wire.dispatch r) (Wire.dispatch t) := by
  unfold Checks at *
  rw [v]
  rfl

theorem Checks.parseNode (v : f.Checks α r t) :
    f.Checks α (Wire.parseNode r) (Wire.parseNode t) := by
  unfold Checks at *
  rw [v]
  rfl

theorem close {a : R} {b : S} (h : α a = b) :
    f.Checks α (done a s) (done b (f.table s)) := by
  subst b
  rfl


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

