import FastLDMI.Blocking.Pipe.Tier.HandleTables

/-! Row interpretation commutes with a slot update and with each complete array pass. -/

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

variable [Fintype I] [Fintype X] [Field K] [DecidableEq K]
open Boot
variable {r : Tagged.Rows I U} {w : Zone I X K}

def cell (f : Translation I U K) (v : Cell I X U) : Cell I X K :=
  ⟨v.used,v.listed,v.key,f.row v.row,v.mark⟩

def cells (f : Translation I U K) (z : X → Cell I X U) := fun a => f.cell (z a)

theorem update_ok (f : Translation I U K) (z : X → Cell I X U) (a : X) (v : Cell I X U) :
    Function.update (f.cells z) a (f.cell v) = f.cells (Function.update z a v) := by
  funext b
  by_cases e : b = a
  · subst b; simp only [cells,Function.update_self]
  simp only [cells,Function.update_of_ne e]

theorem clear_ok (h : f.row r.zero = 0) (xs : List X) :
    Boot.clear (I:=I) (K:=K) xs = project f.cells (Tagged.clear r xs) := by
  have e (a : X) : Boot.blank (I:=I) (K:=K) a = f.cell (Tagged.blank r a) := by
    simp only [Boot.blank,cell,Tagged.blank,h]
  induction xs with
  | nil => exact congrArg (fun g => MM.Result.mk g _) (funext e)
  | cons a xs ih =>
    simp only [Boot.clear,Tagged.clear,ih,e,project,update_ok]

theorem install_ok (f : Translation I U K) (r : Tagged.Rows I U) (w : Zone I X K)
    (z : X → Cell I X U) (xs : List I) :
    Boot.install (Station.use w (f.matrix r.matrix)) (f.cells z) xs =
      project f.cells (Tagged.install r w z xs) := by
  have e (i : I) : Boot.filled (Station.use w (f.matrix r.matrix)) i =
      f.cell (Tagged.filled r w i) := rfl
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [Boot.install,Tagged.install,ih,e,project,update_ok]
    rfl


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

