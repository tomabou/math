import FastLDMI.Audit.MutableLease.Shared
import FastLDMI.Audit.Outside.Packet

/-! # Each of the two packet entries uses the preceding admission result -/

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


def headArgs (v : Bk) (j : Memo.Packet I X K) :=
  let q := arg (v,j)
  let h := right q
  let a := h.compose fun z => ⟨z.a,[.load]⟩
  let x := h.compose fun z => ⟨z.x,[.load]⟩
  (left q).paired (a.paired x)

def tailArgs (v : Bk) (j : Memo.Packet I X K) :=
  let h := right (arg (v,j))
  let b := h.compose fun z => ⟨z.b,[.load]⟩
  let y := h.compose fun z => ⟨z.y,[.load]⟩
  b.paired y

/-- The second arrival needs the packet fields and the updated book.
It does not project the old book from the input frame again. -/
def deliver (v : Bk) (j : Memo.Packet I X K) : Report I X K (Bk) :=
  let u := headArgs v j
  let a := Ticket.test u.value.1 u.value.2.1 u.value.2.2
  let r := tailArgs v j
  let b := Ticket.test (a.issue w).value r.value.1 r.value.2
  ⟨(b.issue w).value,
    (u.events ++ [Steps.Event.jump] ++ r.events ++ [Steps.Event.store,Steps.Event.store,Steps.Event.jump]).length,[a,b]⟩

omit [Fintype I] in
theorem schedule (v : Bk) (j : Memo.Packet I X K) :
    deliver w v j =
    let a := Ticket.test v j.a j.x
    let b := Ticket.test (a.issue w).value j.b j.y
    ⟨(b.issue w).value,33,[a,b]⟩ := rfl

theorem deliver_exact (v : Bk) (j : Memo.Packet I X K) :
    Invoice w (deliver w v j) ((readPacket w).run (v,j)) := by
  have h : spent w [] = 0 := rfl
  simp only [Invoice,schedule,cons_spent,h,Ticket.issue,Ticket.exec,
    (admission_exact w v j.a j.x).1,(admission_exact w ((addMemo w).run (v,j.a,j.x)).value j.b j.y).1]
  refine ⟨by trivial,?_⟩
  simp only [Program.run,receive_time]
  omega

def receiveOne : PacketLog I X K → PhysicalState I X K → Report I X K (PhysicalAnswer I X K)
  | .skip j,m =>
    let t := deliver w m.1 j
    let r := (materializeMask w).run (t.value,j.b)
    ⟨((t.value,m.2),.loss r.value),
      tokenRead 2+test1+callWith 2+t.rest+fetch1+callWith 2+r.cost+pair2+formNode 1+produce 2,
      t.edits⟩
  | .play j d,m =>
    let t := deliver w m.1 j
    let r := observe w m.2 d t.value (∅,∅)
    let y := recolorAnswer w m.2 r.value
    ⟨y.value,tokenRead 2+test1+callWith 2+t.rest+fields 2+pair2+callWith 4+r.rest+
      callWith 2+y.cost+produce 2,t.edits ++ r.edits⟩

theorem receiveOne_exact (p : PacketLog I X K) (m : PhysicalState I X K) :
    Invoice w (receiveOne w p m) (packetMachine w p m) := by
  cases p with
  | skip j =>
    obtain ⟨a,b⟩ := deliver_exact w m.1 j
    simp only [Invoice,receiveOne,packetMachine,a]
    exact ⟨by trivial,by omega⟩
  | play j d =>
    obtain ⟨a,b⟩ := deliver_exact w m.1 j
    obtain ⟨e,f⟩ := restore w m.2 d ((readPacket w).run (m.1,j)).value (∅,∅)
    simp only [Invoice,receiveOne,packetMachine,append_spent,a,e]
    exact ⟨by trivial,by omega⟩

def process : List (PacketLog I X K) → PhysicalState I X K →
    Report I X K (List (Reply I K))
  | [],_ => ⟨[],test1+produce 1,[]⟩
  | p::ps,m =>
    let t := receiveOne w p m
    let u := process ps t.value.1
    ⟨t.value.2::u.value,test1+fields 2+callWith 2+t.rest+fields 2+callWith 2+u.rest+
      push1+produce 1,t.edits ++ u.edits⟩

theorem process_exact (ps : List (PacketLog I X K)) (m : PhysicalState I X K) :
    Invoice w (process w ps m) (packetLoop w ps m) := by
  induction ps generalizing m with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,b⟩ := receiveOne_exact w p m
    obtain ⟨e,f⟩ := ih (packetMachine w p m).value.1
    simp only [Invoice,process,packetLoop,append_spent,a,e]
    exact ⟨by trivial,by omega⟩

end
end FastLDMI.Audit.MutableLease
