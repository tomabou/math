import NR15.Root.DisplayFirstGate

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

theorem FirstLine.tier (d : i ∈ (I₀)) : ((newE) i).tier = true := by
  obtain ⟨_,_,q⟩ := w.forms (e:=e) d
  rw [q]; rfl

theorem FirstLine.keys : Keys (I₀) (I₀) (newE) (newR) (Gate.family (newB)) := by
  refine ⟨fun i d _ => ⟨d,w.tier d⟩,?_,fun i d _ _ h =>
    (h (w.tier (mem_inter.mp d).1)).elim⟩
  intro i d j y _ _
  exact ⟨d,w.tier d,(w.pack.area d).trans (w.pack.area y).symm⟩

theorem FirstLine.input (d : i ∈ (I₀))
    (u : Held z.1.2 z.1.1 (m+(cur)) wire.1) :
    Input ι χ z ((newE) i).area (incoming (newE) i)
      (Gate.incoming (newB) i) (Gate.ink (newB) i) := by
  obtain ⟨_,_,q⟩ := w.forms (e:=e) d
  rw [incoming,q,Gate.incoming,Gate.ink,w.place d]
  have p := Input.compiled (z:=z) w.feeds u (w.index d)
  rw [addr_sum,addr_index d] at p
  exact p

theorem FirstLine.read (d : i ∈ (I₀)) :
    Gate.outgoing (newB) ((newR) i) = ι (out (newE) i) ∧
    Gate.hue (newB) ((newR) i) = χ (out (newE) i) := by
  obtain ⟨_,_,q⟩ := w.forms (e:=e) d
  rw [w.at_new d,out,q,Role.pin,Gate.outgoing,Gate.hue]
  by_cases c : χ x = true
  · rw [ite_eq_left c,w.relay c]; exact ⟨rfl,c.symm⟩
  rw [ite_eq_right c,w.place d]
  exact ⟨ite_eq_right c,(Bool.eq_false_iff.mpr c).symm⟩

theorem FirstLine.mock (d : i ∈ (I₀)) (q : (newR) i ≠ i) :
    Gate.outgoing (newB) i = m+(newR) i ∧ Gate.hue (newB) i = false := by
  obtain ⟨c,g⟩ := w.proxy d q
  rw [g,Gate.outgoing,Gate.hue,w.place d]
  exact ⟨ite_eq_left c,rfl⟩

end NR15.Root.Display
