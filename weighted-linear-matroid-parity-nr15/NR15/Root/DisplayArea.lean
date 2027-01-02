import NR15.Root.DisplayTick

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
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} {u : Flag.Note I F}
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

variable {Y : Cards F} {s : Stack} {G : Lamps} {X₀ : Rotor F}

variable {M : Matrix I I F} {h' δ : I → I} {A₀ T₀ Z₀ : Finset I}
  {ends : Bool → I}

variable (w : Force K M h h' ρ δ S U T₀ Z₀ R V e ends P H ι χ m z r B Y G l t n s)
include w
local notation "motor" => rotor B Y G l t n (tags Y s)
local notation "rest" => survivors T₀ e P R V ∩ H
local notation "keepV" => retained T₀ e P V ∩ H
local notation "cur" => current h' T₀ e P

theorem Force.source_split (a : i ∈ (R \ V) \ P) (b : j ∈ (rest)) (p : i ≠ j) :
    (cur i).area = (cur j).area ↔ (e i).area = (e j).area := by
  have d := (mem_sdiff.mp (mem_sdiff.mp a).1)
  have n := w.atPin d.1
  have c : out e i ∈ (cur i).area := by
    rw [current_free (source_post (w:=w.toFile) w.best.sub a).1]
    exact n
  have u := w.kept_source a (mem_inter.mp b).1 p
  have v := (w.split i d.1 j (w.light.sub (mem_inter.mp b).2) p).resolve_right
    (fun q => d.2 q.1)
  exact iff_of_false (fun h => disjoint_left.mp u c (h ▸ c))
    (fun h => disjoint_left.mp v n (h ▸ n))

theorem Force.area (a : i ∈ (rest)) (b : j ∈ (rest)) :
    (cur i).area = (cur j).area ↔ (e i).area = (e j).area := by
  by_cases p : i = j
  · simp [p]
  rcases mem_union.mp (mem_inter.mp a).1 with u|u
  · exact w.source_split u b p
  rcases mem_union.mp (mem_inter.mp b).1 with v|v
  · rw [eq_comm,w.source_split v a (Ne.symm p),eq_comm]
  exact w.old_area u v

theorem Force.alternative (a : i ∈ (rest)) :
    Free e P i ∨ i ∈ retained T₀ e P V ∧ (e i).tier ≠ true := by
  rcases (w.living (mem_inter.mp a).2).mp (mem_inter.mp a).1 with v|v
  · exact .inl v
  obtain ⟨b,c⟩ := mem_rewired.mp v
  exact .inr ⟨b,((mem_retained.mp b).2.resolve_left c).1⟩

theorem Force.tier (a : i ∈ (rest)) : (cur i).tier = (e i).tier := by
  rcases w.alternative a with f|⟨b,c⟩
  · rw [current_free f]
  rw [w.swap_star b c,Bool.eq_false_iff.mpr c]
  rfl

theorem Force.code (a : i ∈ (rest)) : Display.code (cur i) = Display.code (e i) := by
  rcases w.alternative a with f|⟨b,c⟩
  · rw [current_free f]
  obtain ⟨_,_,_,d⟩ := Valid_second (w.valid _ (mem_retained.mp b).1) c
  rw [w.swap_star b c,d]
  rfl

end NR15.Root.Display
