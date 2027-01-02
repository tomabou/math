import NR15.Root.DisplayFirstAt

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

theorem FirstLine.hide (d : i ∈ (I₀)) (u : j ∈ (I₀)) :
    Gate.gate (newB) j ((newR) i) = false := by
  refine Bool.eq_false_iff.mpr fun y => ?_
  obtain ⟨_,q,z⟩ := Gate.gate_iff.mp y
  have g := (Gate.existsAt_iff.mp z).2.1
  rw [w.at_new d] at q g
  by_cases p : χ x = true
  · rw [ite_eq_left p] at q; exact q.not_ge (in_zone.mp u).2.le
  rw [ite_eq_right p] at q
  rw [ite_eq_right p,Gate.born,Gate.born,w.place d,w.place u] at g
  exact (wall_strict (t:=t) q u).not_ge g

theorem FirstLine.live_relay (p : Gate.sources B ≤ (cur)) (q : t+(count) < b)
    (d : i ∈ (I₀)) (a : (newR) i ≠ i) :
    Gate.gate (newB) ((newR) i) i = true := by
  obtain ⟨u,v⟩ := w.proxy d a
  rw [v,Gate.gate_iff,cols_grow p,Gate.existsAt_iff,rows_grow,Gate.born,Gate.born,Gate.expiry,
    w.place d,w.relay u]
  rw [width,ite_eq_left u,← Nat.add_assoc] at q
  exact ⟨mem_union_right _ (w.at_last u),(in_zone.mp d).2,mem_union_right _ (w.in_lane d),
    (wall_low d).2.trans (Nat.le_succ _),q⟩

theorem FirstLine.positions : Places (I₀) (I₀) (newR) := by
  refine ⟨Subset.refl _,?_,?_,fun _ d _ => d,?_⟩
  · intro i d
    rw [w.at_new d]; split
    · exact (in_zone.mp d).2.le
    exact le_rfl
  · intro i d p u
    rw [(w.proxy d p).2] at u
    exact (in_zone.mp u).2.false
  intro i d j p q g
  rw [w.at_new d] at g ⊢
  rw [w.at_new p]
  by_cases a : χ x = true <;> simp [a] at g ⊢
  omega

end NR15.Root.Display
