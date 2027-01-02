import NR15.Root.DisplayFirstValue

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

theorem FirstLine.panel (p : Gate.sources B ≤ (cur)) (q : t+(count) < b)
    (u : Held z.1.2 z.1.1 (m+(cur)) wire.1)
    (d : Spare z.1.2 z.1.1 (m+(cur)+(len))) :
    Panel ι χ m z (newE) (I₀) (I₀) (newR) (newB) := by
  refine ⟨w.positions,?_,?_,fun _ d => (w.read d).1,fun _ d => (w.read d).2,
    fun _ d => w.mock d,fun _ d => w.input d u,?_,w.keys,?_,?_,
    fun _ d _ v _ => w.hide d v,fun _ d => w.live_relay p q d,?_⟩
  · rw [w.fill,rows_grow]; exact subset_union_right
  · intro i d
    exact iff_of_true (p.trans (in_zone.mp d).1) d
  · intro i y f
    obtain ⟨c,g⟩ := w.proxy y f
    rw [g,Gate.incoming,Gate.ink,w.relay c,← Nat.add_assoc]
    exact ⟨rfl,rfl,d⟩
  · intro i y j v h a
    rw [w.fill] at y v
    rw [w.family y,w.family v] at a
    exact (h a).elim
  · intro i y j v _ h
    exact (h (((w.pack (e:=e)).area y).trans ((w.pack (e:=e)).area v).symm)).elim
  intro i y j v _ k f
  rw [w.hide f y,w.hide f v]
theorem FirstLine.card_in (d : i ∈ (I₀)) :
    (newY) i =
      card 1 (cur) (Display.proxy (cur) (len) (χ x) i) s
        (Wires.arms wire (slotIndex (cur) (len) i),owner,control) := by
  rw [write_in (in_zone.mp (w.in_lane d)),firstCard]
  exact ite_eq_left (in_zone.mp d).2

theorem FirstLine.label : Labels ι χ m (newE) (I₀) (newR) (newB) (newY) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i d
    obtain ⟨_,_,p⟩ := w.forms (e:=e) d
    rw [kind,w.card_in d,p];rfl
  · intro i d
    rw [reprAt,w.card_in d,w.at_new d];rfl
  · intro i d p
    obtain ⟨c,g⟩ := w.proxy d p
    rw [g,kind,Display.key,Display.key,w.card_in d,write_in (in_zone.mp (w.at_last c)),firstCard,
      ite_eq_right (lt_irrefl _)]
    exact ⟨rfl,rfl⟩
  · intro i d j u
    rw [Display.key,Display.key,w.card_in d,w.card_in u,
      (w.pack (e:=e)).area d,(w.pack (e:=e)).area u]
    exact iff_of_true rfl rfl

  · intro i d
    obtain ⟨_,_,p⟩ := w.forms (e:=e) d
    rw [Hall.chosen,weight,p,inkAt,w.card_in d]
    exact w.patch (w.index d)
  · intro i d _
    rw [(w.pack (e:=e)).area d,blockAt,w.card_in d];exact w.list
  · intro i d T l k r
    obtain ⟨_,_,p⟩ := w.forms (e:=e) d
    rw [p] at r;cases r
  intro i d _
  obtain ⟨_,_,p⟩ := w.forms (e:=e) d
  rw [weight,p]
  exact ⟨_,w.mono⟩

end NR15.Root.Display
