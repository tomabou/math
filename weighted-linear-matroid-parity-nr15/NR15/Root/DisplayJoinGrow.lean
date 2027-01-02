import NR15.Root.DisplayLayoutGrow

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

variable {places : ℕ → Gate.Place} {labels : ℕ → Card F}
local notation "newB" => grow B n places
local notation "newY" => write Y (Gate.extent B) n labels

variable (v : Layout B Y t b) (c : Starts B places n t b)
    (p : ∀ i ∈ zone B n, key labels i = Gate.extent B)
include v c p

variable (q₀ : Snapshot ι χ m z e H V r B Y (Gate.extent B) t)
    (p₀ : Credit z z' (m+Gate.extent B))
    (a₀ : plus r J = zone B n)
    (d₀ : Panel ι χ m z' e J J r (grow B n places))
    (s₀ : ∀ i ∈ H, ∀ j ∈ J, (e i).area ≠ (e j).area)
include q₀ p₀ a₀ d₀ s₀

theorem Layout.join : Join ι χ m z' e H (V ∩ H) J r (newB) := by
  have d : Span B Y z (newB) (newY) z' t m := v.span c p₀
  have u := ((q₀.credit p₀).transfer d.toFuture le_rfl)
  refine ⟨u.panel,d₀,?_,?_,s₀,?_⟩
  · intro i h j y
    exact (q₀.size _ h).trans_le (in_zone.mp (a₀.subset y)).1
  · intro i h j y
    exact d.fresh _ (q₀.panel.pure h) _ (d₀.pure y) (fun g =>
      (Gate.row.mp (Gate.sub _ g)).1.not_ge (in_zone.mp (a₀.subset y)).1)
  intro i h j y
  rw [v.look c (a₀.subset (more y)) (q₀.size _ (lift h))]
  exact (q₀.focus _).mpr (lift h)

theorem Layout.merged (u₀ : Labels ι χ m e J r (newB) (newY)) :
    Snapshot ι χ m z' e (H ∪ J) (V ∪ J) r (newB) (newY)
      (Gate.extent (newB)) (t+n) := by
  have d : Span B Y z (newB) (newY) z' t m := v.span c p₀
  have a := ((q₀.credit p₀).transfer d.toFuture le_rfl)
  have g := v.join c p q₀ p₀ a₀ d₀ s₀
  have h : (V ∪ J) ∩ (H ∪ J) = (V ∩ H) ∪ J := by
    ext i; simp only [mem_inter,mem_union]; tauto
  have b : plus r (H ∪ J) = plus r H ∪ zone B n := by rw [plus_union,a₀]
  refine ⟨by rw [h]; exact g.panel,g.label a.label u₀ ?_,?_,?_,?_,le_rfl,d.bound_next⟩
  · intro i y j f
    rw [v.old_key (q₀.panel.active (more y)),new_key p (a₀.subset (more f))]
    exact ((v.small _ (q₀.panel.active (more y))).trans_lt (q₀.size _ (more y))).ne
  · rw [b]; exact v.focus c q₀.focus
  · rw [h]; exact v.window c q₀.focus q₀.window b (by rw [plus_union,a₀])
  exact fun _ u => (Gate.row.mp (g.panel.active u)).1

end NR15.Root.Display
