import NR15.Root.DisplayClock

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
variable {α β : Bool}  {p q Z : ℕ}

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {places : ℕ → Gate.Place} {labels : ℕ → Card F}
local notation "newB" => grow B n places
local notation "newY" => write Y (Gate.extent B) n labels

variable (v : Clock B t b) (c : Starts B places n t b)
include v c

omit v c in
theorem old_grow (a : i ∈ Gate.rows B) :
    Gate.existsAt (newB) i k = Gate.existsAt B i k := by
  have q : i ∈ Gate.rows (newB) := rows_grow.symm.subset (mem_union_left _ a)
  rw [Bool.eq_iff_iff,Gate.existsAt_iff,Gate.existsAt_iff,and_iff_right q,and_iff_right a,
    Gate.born,Gate.expiry,grow_old a]
  exact Iff.rfl

omit v in
theorem Starts.present (a : i ∈ zone B n) :
    Gate.existsAt (newB) i (t+n) = true := by
  rw [Gate.existsAt_iff,Gate.born,Gate.expiry,grow_new a,rows_grow]
  exact ⟨mem_union_right _ a,(c.born _ a).2,by rw [c.stop _ a]; exact c.valid⟩

theorem Clock.span (d : Credit z z' (m+Gate.extent B)) :
    Span B Y z (newB) (newY) z' t m := by
  have a : Gate.rows B ⊆ Gate.rows (newB) := by rw [rows_grow]; exact subset_union_left
  refine ⟨⟨preserves (Subset.refl _) a rfl (fun _ p => grow_old p),Nat.le_add_right _ _,
    ?_,?_,fun _ p => write_before (Gate.row.mp p).1⟩,d,v.short,?_⟩
  · intro i p h
    rw [rows_grow,mem_union] at p
    exact p.resolve_right fun u => h.not_ge (in_zone.mp u).1
  · intro l h i
    by_cases y : i ∈ Gate.rows B
    · exact old_grow y
    rw [Bool.eq_iff_iff,Gate.existsAt_iff,Gate.existsAt_iff]
    refine iff_of_false (fun n => ?_) (fun n => y n.1)
    have g := (mem_union.mp (rows_grow.subset n.1)).resolve_left y
    have m := n.2.1
    rw [Gate.born,grow_new g] at m
    exact (c.born _ g).1.not_ge (m.trans h)
  intro i p j q r
  have g := (mem_union.mp ((cols_grow v.short).subset q)).resolve_left r
  rw [Gate.family,Gate.family,grow_old (Gate.sub _ p),grow_new g]
  exact (((v.family _ p).trans_lt (Gate.row.mp (Gate.sub _ p)).1).trans_le
    (c.family _ g).1).ne

end NR15.Root.Display
