import NR15.Root.GalleryTicket
import NR15.Root.DisplayMoves

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Gallery
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}

variable (w : Accepted M W U o a rank γ id v s₀ h N kit u u₂ u₁ p₁ q₁ p₀ q₀ Q i x P H rep k₀ m)
include w

variable (d : Delivered (remaining M o a U) rank o a u₂.S (W \ U) u₂.V u₂.e i x P b Z)
    (pre : Phase.Seen M W U o a rank γ id v s₀.1)
    (nc : NoCycle (remaining M o o ∅) rank o o)
include d pre
local notation "kT" => assign ((v,u₁.c),u₁.d,rep)
local notation "tT" => Turn.ticket R G v s₀ kT
local notation "yT" => Turn.newValue v s₀ kT
local notation "B₀" => keepAt u₁ (Prod.snd (Prod.fst (Prod.snd rep)))
local notation "beforeK" => remaining M o a U
local notation "afterK" => remaining M o b (U ∪ Z)
local notation "toS" => activeSet rank o b u₂.S
local notation "toH" => activeOwner rank o b u₂.S
local notation "toW" => (toS ∪ namesOf Y ((W \ U) \ Z))
local notation "points" => pair (pivot I o a i) x
local notation "ι" => slot v id
local notation "shade" => color γ

theorem updated : Record M W (U ∪ Z) o b rank γ id v yT :=
  Turn.next_record w.hit.claim d pre (issued w pre.toRecord)

include nc
theorem force :
    Display.Force beforeK afterK h toH (priority I rank) (convert I Y) u₂.S (namesOf Y (W \ U))
      toS toW u₂.R u₂.V u₂.e points P H ι shade (capacity v) (Cargo.notes u₂.c) u₂.g B₀
      (Cargo.book u₁.c) (lamps v yT) (Cargo.mass u₂.c) (Cargo.tick u₂.c) (Cargo.cap u₂.c)
      (Turn.fromTicket kT) :=
  w.hit.claim.force d pre.toRecord (updated w d pre) nc w.head.stop.rack.packed.surface.bound
    w.hit.group.light w.panel.1 w.panel.2.1 w.panel.2.2.1 w.panel.2.2.2
    w.head.stop.rack.packed.layout.valid (issued w pre.toRecord).list

theorem written (p : Phase.Period M W U V₀ o a c rank γ id v s₀) :
    Hall.Written P H u₂.g (Hall.echo beforeK u₂.e points P)
      (Turn.receipt tT).2.2.1 :=
  Turn.written w.hit.claim d pre (issued w pre.toRecord) p R G
    (by rw [inter_comm]; exact w.panel.1.toPlaces) (force w d pre nc).keys

end NR15.Root.Board.Gallery
