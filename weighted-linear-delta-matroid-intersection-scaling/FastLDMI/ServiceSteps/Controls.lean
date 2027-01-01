import FastLDMI.ServiceSteps.Effect

/-! # Unpacking the nine control fields without copying their tuple at unit cost -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ServiceSteps
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Audit.MarkedTrace (Run)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K : Type} {m i n x y N u : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "RequestT" => Cache.Rig.Request T I K
local notation "Found" => Cache.Rig.Exposed T I K
local notation "Reply" => Marked.Answer T I
local notation "PageT" => Tier.Tail.Progress T I K
local notation "DemandT" => Listing.Demand.Arg (Packet T I K) RequestT Found Reply
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}

open Tier.Emit
variable {g : Hardware}

open Steps (Evaluation)

/-- Each projection reads a record and one field. The following slot
keeps the result while the other fields are unpacked. -/
def split (x : A × B) : Evaluation (A × B) :=
  ⟨(x.1,x.2),[.load,.load,.store,.load,.load,.store]⟩

def pack (x : A) (y : B) : Evaluation (A × B) :=
  ⟨(x,y),[.load,.load,.store,.store]⟩

def last (x : A × B) : Evaluation (A × B) :=
  let p := split x
  let s := pack p.value.1 p.value.2
  ⟨s.value,p.events ++ s.events⟩

def keep (x : A × B) (k : B → Evaluation B) : Evaluation (A × B) :=
  let p := split x
  let q := k p.value.2
  let s := pack p.value.1 q.value
  ⟨s.value,p.events ++ q.events ++ [.jump] ++ s.events⟩

def decode (x : Global.Spiral.Public) : Evaluation Global.Spiral.Public :=
  keep x fun a => keep a fun b => keep b fun c => keep c fun d =>
  keep d fun e => keep e fun f => keep f last

theorem last_exact (x : A × B) : (last x).Emits x 10 := ⟨rfl,rfl⟩

theorem keep_exact (x : A × B) {k : B → Evaluation B} {n : ℕ}
    (h : (k x.2).Emits x.2 n) : (keep x k).Emits x (11+n) := by
  obtain ⟨v,t⟩ := h
  refine ⟨?_,?_⟩
  · change (x.1,(k x.2).value) = x
    rw [v]
  · simp only [keep,split,pack,List.length_append,List.length_cons,List.length_nil,t]
    omega

theorem decode_exact (x : Global.Spiral.Public) : (decode x).Emits x 87 := by
  unfold decode
  apply keep_exact (n:=76)
  apply keep_exact (n:=65)
  apply keep_exact (n:=54)
  apply keep_exact (n:=43)
  apply keep_exact (n:=32)
  apply keep_exact (n:=21)
  apply keep_exact (n:=10)
  exact last_exact _

theorem decode_unpack (x : Global.Spiral.Public) :
    (decode x).Emits (unpack x).val (unpack x).time :=
  ⟨(decode_exact x).1.trans (unpack_val x).symm,
    (decode_exact x).2.trans (unpack_time x).symm⟩

end
end FastLDMI.ServiceSteps
