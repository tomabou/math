import NR15.Root.DisplayFirstPanel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {s q : Stack} {paint : Mem Bool} {D₁ : List I}

variable {wire : Wires.Flagged F} {owner : Mem ℕ} {control : Mem F} {P₀ : Port.Factors F}
open NR15.Flag.Ordered.TF (emitted)

variable (w : FirstLine K h ρ S x f L ι χ m s wire owner control)
include w
local notation "cur" => Gate.extent B
local notation "len" => Wires.len (Prod.fst wire)
local notation "I₀" => zone B (len)
local notation "count" => width (len) (χ x)
local notation "lane" => zone B (count)
local notation "newE" => stamp e S x f L (cur)
local notation "newR" => retag r (proxy (cur) (len) (χ x)) (cur)
local notation "pins" => firstPlace (cur) t b m (ι x) (χ x) wire
local notation "marks" => firstCard (cur) s (χ x) wire owner control
local notation "newB" => grow B (count) (pins)
local notation "newY" => write Y (cur) (count) (marks)

theorem FirstLine.added (p : Gate.sources B ≤ (cur)) (q : t+(count) < b)
    (credit : Credit z z' (m+(cur)))
    (u : Held z'.1.2 z'.1.1 (m+(cur)) wire.1)
    (d : Spare z'.1.2 z'.1.1 (m+(cur)+(len))) :
    Added K h ρ ι χ m z z' B Y t b (count) e (newE) r (newR) (.first S x f)
      (I₀) (pins) (marks) :=
  ⟨w.start q,fun _ y => w.key y,credit,fun _ a => stamp_earlier a,
    fun _ a => retag_old a,w.fill,w.pack,w.panel p q u d,w.label⟩

theorem FirstLine.expose {p₀ q₀ Z : ℕ} {s₀ : Stack} {permit : ℕ → Finset I → Prop}
    (p : Gate.sources B ≤ (cur)) (q : t+(count) < b)
    (u : Ready ι χ m Z permit D z (m+(cur)) p₀ q₀)
    (v : Sized χ S wire.1 Z)
    (d : Base ι χ m s₀ (Port.base D) permit) :
    let y := Carrier.append m (Port.width D) s₀ z (m+(cur)) wire.1
    Added K h ρ ι χ m z y B Y t b (count) e (newE) r (newR) (.first S x f)
      (I₀) (pins) (marks) ∧
    Ready ι χ m Z permit D y (m+Gate.extent (newB)) (p₀+S.card) (q₀+(Spine.dark χ S).card) := by
  intro y
  have a := u.append le_rfl w.feeds v d
  refine ⟨w.added p q (Credit.append _) Carrier.added (a.legal.spare le_rfl),a.slide ?_⟩
  rw [extent_grow,width]
  omega


end NR15.Root.Display
