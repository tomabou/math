import FastLDMI.Gate.Sites

/-! # Search arguments are recovered from the actual issued words -/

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

/-- Inspect only genuine solve operands of the service, in the
book-independent alphabet. -/
def access (P : Found → Prop) (w : Roster.Word m i K) : Prop :=
  ∀ (α : I → ℤ) (x : Found),
    w = .service (.batch α) (some (Listing.Demand.Arg.solve x)) → P x

variable {f : Roster.Action m i K} (e : Roster.Matches b f) (P : Cache.Rig.Exposed (Tips m i) (Fin i) K → Prop)

def admitted (i : Listing.Instruction b) : Prop :=
  access P (e.emit i)

theorem other (z : Listing.Label i) (arg : (atLabel b z).body.Arg)
    (hz : ∀ α, z ≠ .batch α) : admitted e P (.service z arg) := by
  intro α x w
  exact False.elim (hz α (Roster.Word.service.inj w).1)

theorem skipped (s : ServiceSteps.Setup m i K) (α : I → ℤ)
    (x : Option DemandT)
    (h : ∀ v, x = some (.solve v) → allowed s v) :
    admitted (tableMatch s) (allowed s) (.service (.batch α) x) := by
  intro β z w
  change Roster.Word.service (.batch α) x =
    .service (.batch β) (some (Listing.Demand.Arg.solve z)) at w
  obtain ⟨a,u⟩ := Roster.Word.service.inj w
  cases a
  exact h _ (eq_of_heq u)

theorem written (s : ServiceSteps.Setup m i K) (α : I → ℤ)
    (u : Listing.Script DemandT)
    (h : ∀ v, Listing.Command.feed (Listing.Demand.Arg.solve v) ∈ u → allowed s v) :
    ∀ w ∈ Listing.emit (mounted s) (.batch α) (Listing.prepend u),
      admitted (tableMatch s) (allowed s) w := by
  intro w e
  obtain ⟨a,b,rfl⟩ := List.mem_map.mp e
  change a ∈ Listing.Command.feed (none : Option DemandT) :: .unit .store :: u.map Listing.later at b
  rcases List.mem_cons.mp b with rfl|b
  · exact skipped s α none (by simp)
  rcases List.mem_cons.mp b with rfl|b
  · intro _ _ e
    cases e
  obtain ⟨c,d,rfl⟩ := List.mem_map.mp b
  cases c with
  | unit j =>
    intro _ _ e
    cases e
  | feed x =>
    apply skipped s α (some x)
    intro v e
    obtain rfl := Option.some.inj e
    exact h v d

end
end FastLDMI.Gate
