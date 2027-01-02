import NR15.Tier.PkEvents
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {rX : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open NR53.Postorder Split.Pages Split.Pages.Compressed
open Phys.Bands
variable {c d : Fin k} {I : Type*} {T : I → ℝ}

namespace Segments
variable {r₀ : Fin (ends u).1}

open Phys.Reader.Collect.Balance
variable {M : Mem (Front.Pile F)} {j : Fin (ends u).1} {i : Fin n}


structure Certified (h : Plan n u) (g : Positive n u) (t : ℕ) (r : Rack F) : Prop where
  labels : ∀ i : Fin n, r.1 i.val = mark u t i
  prices : ∀ i : Fin n, r.2.1 i.val = payline u t i
  initial : ∀ i : Fin n, slot u t i = leafPtr i → r.2.2.1 i.val = leafPtr i
  past : ∀ (i : Fin n) (w : Fin u.1.2.1), slot u t i = (true,w.val,0) →
    r.2.2.1 i.val = (schedule h g).ptr w

theorem begin_certified (h : Plan n u) (g : Positive n u) :
    Certified h g 0 (start (skin u)) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => id,?_⟩
  intro i w e
  exact False.elim (Nat.not_lt_zero _ (slot_age h e))

abbrev Stage (F : Type) := Detailed F × ℕ × Rack F

namespace Stage
variable (x : Stage F)

def base := prior x.1.1.2.1 x.2.1
def last := x.1.1.2.1.2 x.2.1
def raw := x.1.1.1.1
def width := x.raw.1.1
def length := x.raw.1.2.1
def head := pivot x.raw x.base
def r := x.2.2
def entered := x.1.1.2.2.2 x.2.1
def atTime := x.1.1.2.2.1
def spent := spentIn x.1.1 x.2.1
def writeLabels := tab 0 x.width fun i => if x.entered i ≤ x.last then x.head else x.r.1 i
def writePrices := tab 0 x.width fun i => if x.head = i then x.r.2.1 i + x.spent i
    else x.r.2.1 i - x.spent i
def record : Pointer := if x.base = x.last then (true,2*x.last,0) else (true,2*x.last+1,1)
def writeNames := store x.r.2.2.1 x.head x.record
def trail (t : ℕ) := if x.base = t then x.r.2.2.1
    else store x.r.2.2.1 x.head (true,2*x.base,0)

def frame (B : Recovery.Book F) : Rack F := (x.writeLabels,x.writePrices,x.writeNames,B)
end Stage

def stage (u : Supply F) (M : Mem (Front.Pile F)) (j : Fin (ends u).1) (r : Rack F) :
    Stage F := (detail (state u M),j.val,r)

variable {rack : Rack F}
theorem at_base (j : Fin (ends u).1) : (stage u M j rack).base = beginAt u j.val := by
  change prior (state u M).2.1 j.val = prior (ends u) j.val
  rw [ends_state]

theorem at_last (j : Fin (ends u).1) : (stage u M j rack).last = finish u j.val := by
  change (state u M).2.1.2 j.val = finish u j.val
  rw [ends_state];rfl

theorem at_head (j : Fin (ends u).1) : (stage u M j rack).head = leader u j.val := by
  rw [Stage.head,at_base];rfl

theorem at_width (h : Plan n u) :
    (stage u M j rack).width = n := h.width

theorem at_enter (h : Plan n u) (j : Fin (ends u).1) (i : Fin n) :
    (stage u M j rack).entered i.val = enter u j.val i.val :=
  first_read h.width j i

theorem pointer_eq (h : Plan n u) (g : Positive n u) (j : Fin (ends u).1) :
    (stage u M j rack).record = (schedule h g).ptr (upper j) := by
  rw [Stage.record,at_last,at_base,Schedule.ptr,Schedule.base,show (schedule h g).band (upper j) = j from (schedule h g).endAt j]
  change (if beginAt u j.val = finish u j.val then _ else _) =
    if lower j = upper j then (true,2*finish u j.val,0) else (true,2*finish u j.val+1,1)
  simp only [Fin.ext_iff,lower,upper]

end Segments
end Fast
end NR53.Recovery.Mid.Fir
