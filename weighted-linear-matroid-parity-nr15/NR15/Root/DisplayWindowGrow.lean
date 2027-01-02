import NR15.Root.DisplayFutureGrow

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

theorem Clock.look (u : j ∈ zone B n) (p : i < Gate.extent B) :
    Gate.gate (newB) j i = Gate.existsAt B i t := by
  have g : j ∈ Gate.cols (newB) := by
    rw [cols_grow v.short]; exact mem_union_right _ u
  rw [Bool.eq_iff_iff,Gate.gate_iff,and_iff_right g,
    and_iff_right (p.trans_le (in_zone.mp u).1),Gate.born,grow_new u]
  by_cases a : i ∈ Gate.rows B
  · rw [old_grow a,v.delay (c.born _ u).1.le ((c.born _ u).2.trans_lt c.valid)]
  rw [Gate.existsAt_iff,Gate.existsAt_iff,rows_grow,mem_union]
  exact iff_of_false (fun x => p.not_ge (in_zone.mp (x.1.resolve_left a)).1) (fun x => a x.1)

theorem Clock.focus (f : Focus B H t) :
    Focus (newB) (H ∪ zone B n) (t+n) := by
  intro i
  rw [mem_union,← f i]
  by_cases y : i ∈ zone B n
  · exact iff_of_true (c.present y) (.inr y)
  rw [or_iff_left y]
  by_cases a : i ∈ Gate.rows B
  · rw [old_grow a,v.delay (Nat.le_add_right _ _) c.valid]
  rw [Gate.existsAt_iff,Gate.existsAt_iff,rows_grow,mem_union]
  exact iff_of_false (fun x => y (x.1.resolve_left a)) (fun x => a x.1)

theorem Clock.window (f : Focus B (plus r H) t) (g₀ : Window B H V r)
    (d : plus g R = plus r H ∪ zone B n)
    (q : plus g J = plus r V ∪ zone B n) :
    Window (newB) R J g := by
  constructor
  · intro i p
    rw [mem_sdiff,rows_grow,cols_grow v.short,mem_union,mem_union] at p
    rw [d]
    exact mem_union_left _ (g₀.unit (mem_sdiff.mpr
      ⟨p.1.resolve_right (fun x => p.2 (.inr x)),fun x => p.2 (.inl x)⟩))
  intro j e i h
  rw [q,mem_union] at e
  rw [d]
  obtain ⟨u,b,x⟩ := Gate.gate_iff.mp h
  have y := Gate.row.mp (Gate.existsAt_iff.mp x).1
  by_cases p : i ∈ zone B n
  · exact mem_union_right _ p
  have l : i < Gate.extent B := lt_of_not_ge fun v => p (in_zone.mpr ⟨v,y.1⟩)
  apply mem_union_left
  rcases e with e|e
  · have z := (mem_union.mp ((cols_grow v.short).subset u))
    by_cases a : j ∈ zone B n
    · rw [v.look c a l] at h; exact (f _).mp h
    have t₀ := (mem_union.mp (rows_grow.subset (Gate.existsAt_iff.mp x).1)).resolve_right p
    have v₀ := z.resolve_right a
    refine g₀.path _ e i (Gate.gate_iff.mpr ⟨v₀,b,?_⟩)
    rw [old_grow t₀,Gate.born,grow_old (Gate.sub _ v₀)] at x
    exact x
  rw [v.look c e l] at h; exact (f _).mp h

end NR15.Root.Display
