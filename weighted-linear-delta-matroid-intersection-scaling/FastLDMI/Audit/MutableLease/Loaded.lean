import FastLDMI.Audit.MutableLease.Book

/-! # The conditional link sees the return value of the load -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000

open Blocking.Route Blocking.Route.Pipe.Memo.Conveyor
open Control
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (w : Zone I X K)
local notation "Bk" => CacheBook I X K
local notation "Fd" => ForkData I X K
local notation "Si" => Sides I
local notation "Pick" => Bk × Reply I K


def loaded (v : Bk) (b a : X) (x : I → K) (z : Bool) : Report I X K (Bk) :=
  let j := Ticket.fresh v a x
  if z then
    let r := (linkCells w).run ((j.issue w).value,a,b,∅)
    ⟨r.value,callWith 3+test1+fetch1+callWith 4+r.cost+produce 1,[j]⟩
  else ⟨(j.issue w).value,callWith 3+test1+produce 1,[j]⟩

theorem loaded_exact (v : Bk) (b a : X) (x : I → K) (z : Bool) :
    Invoice w (loaded w v b a x z) (loadFresh w v b a x z) := by
  have nil : spent w [] = 0 := rfl
  cases z <;>
    simp only [Invoice,loaded,loadFresh,Bool.false_eq_true,if_false,if_true,
      cons_spent,nil,Ticket.exec,Ticket.issue,(write_exact w v a x).1] <;>
    exact ⟨by trivial,by omega⟩

def short : FlatLog I X K → Bk → Report I X K (Bk × Option (Plan I K))
  | .stop a b,v =>
    let t := flatMachine w (.stop a b) v
    ⟨t.value,t.cost,[]⟩
  | .lift a b e x z d,v =>
    let t := loaded w v b e x z
    let r := submitMachine w a e d t.value
    let u := pathJoin w a b e r.value
    ⟨u.value,tokenRead 3+readNode 3+callWith 5+t.rest+callWith 4+r.cost+
      callWith 4+u.cost+produce 2,t.edits⟩

theorem short_exact (d : FlatLog I X K) (v : Bk) :
    Invoice w (short w d v) (flatMachine w d v) := by
  cases d with
  | stop a b => exact no_edits w (flatMachine w (.stop a b) v)
  | lift a b e x z d =>
    obtain ⟨p,q⟩ := loaded_exact w v b e x z
    simp only [Invoice,short,flatMachine,p]
    exact ⟨by trivial,by omega⟩

def frame (b : X) (s : Si) (u : Option (X × (I → K))) (d : FlatLog I X K) (v : Bk) :
    Bill I X K :=
  let j := Ticket.flat v u
  let a := short w d (j.issue w).value
  let r := closeFlat w b s u a.value
  ⟨r.value,callWith 2+callWith 2+a.rest+callWith 4+r.cost+produce 2,j :: a.edits⟩

theorem frame_exact (b : X) (s : Si) (u : Option (X × (I → K))) (d : FlatLog I X K)
    (v : Bk) : Invoice w (frame w b s u d v) (frameFlat w b s u d v) := by
  obtain ⟨p,q⟩ := short_exact w d (storeFresh w v u).value
  simp only [Invoice,frame,frameFlat,cons_spent,Ticket.issue,Ticket.exec,(store_exact w v u).1,p]
  exact ⟨by trivial,by omega⟩


end
end FastLDMI.Audit.MutableLease
