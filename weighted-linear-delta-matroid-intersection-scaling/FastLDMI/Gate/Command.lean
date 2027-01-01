import FastLDMI.Execution.Roster.Select

/-! # Erasure and recovery for the physical batch command -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Gate
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 650000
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


local notation "H" => HeapTree (Entry.Code.width m i) m
local notation "Pg" => Raw.Page m i K
local notation "Rq" => Request T W
local notation "Pkt" => Packet T I K

open Numeric.Machine

variable {q : Bank m i K}

/-- Only the relation for the batch is restricted. All other
instructions, including watch and the movement routines, are shared. -/
def narrower (q p : Bank m i K) : Prop :=
  q = { p with high := { p.high with batch := q.high.batch } } ∧
    ∀ α x y t, q.high.batch α x y t → p.high.batch α x y t

def accepted (q : Bank m i K) (α : I → ℤ) (x : Pkt) : Prop :=
  ∃ y t, q.high.batch α x y t

theorem report {a b : Scaling.Task Pkt Pkt}
    (rel : ∀ x y t, a x y t → b x y t) {x y : Pg} {t : ℕ}
    (h : storeBand a x y t) :
    storeBand b x y t ∧ ∃ e, x.extra = some e ∧ ∃ v k, a (x.mem,e) v k := by
  unfold storeBand Action.decode at h ⊢
  cases e : x.extra with
  | none =>
    rw [e] at h
    obtain ⟨_,f,_⟩ := h
    exact False.elim f
  | some v =>
    rw [e] at h
    obtain ⟨k,g,rfl⟩ := h
    change Action.chain _ _ _ _ at g
    obtain ⟨w,j,l,⟨u,d,rfl⟩,r,rfl⟩ := g
    exact ⟨⟨_,⟨w,_,_,⟨_,rel _ _ _ d,rfl⟩,r,rfl⟩,rfl⟩,⟨v,rfl,w,u,d⟩⟩

theorem command_mono (h : narrower q p) {a : Rq} {t : H} {x y : Pg} {k : ℕ}
    (e : Global.command q t x a y k) : Global.command p t x a y k := by
  have s : Global.command q t x a =
      Global.command { p with high := {p.high with batch := q.high.batch} } t x a :=
    congrArg (fun r => Global.command r t x a) h.1
  rw [s] at e
  cases a <;> first | exact e | exact (report (h.2 x.digits) e).1

theorem execute_mono (h : narrower q p) (t : H) (x : Pg) (a : Rq) (y : Pg) (k : ℕ)
    (e : Global.execute q t x a y k) : Global.execute p t x a y k := by
  obtain ⟨w,j,l,c,r,u⟩ := e
  exact ⟨w,j,l,c,command_mono h r,u⟩

theorem extract {t : H} {x y : Pg} {k : ℕ}
    (e : Global.execute q t x .batch y k) :
    ∃ v, x.extra = some v ∧ accepted q x.digits (x.mem,v) := by
  obtain ⟨w,j,l,c,r,u⟩ := e
  have a : w = x := c.1
  subst w
  exact (report (a:=q.high.batch x.digits) (b:=q.high.batch x.digits)
    (fun _ _ _ g => g) r).2

end
end FastLDMI.Gate
