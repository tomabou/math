import NR15.Root.DisplayJoin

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

variable (w : Join ι χ m z e H V J r B)
include w

theorem Join.keys : Keys (V ∪ J) (H ∪ J) e r (Gate.family B) := by
  refine ⟨?_,?_,?_⟩
  · intro i h b
    rcases mem_union.mp h with a|a
    · have p := w.left.keys.fresh _ a b
      exact ⟨mem_union_left _ p.1,p.2⟩
    exact ⟨mem_union_right _ a,(w.right.keys.fresh _ a b).2⟩
  · intro i h j g d s
    rcases mem_union.mp h with a|a <;> rcases mem_union.mp g with b|b
    · have p := w.left.keys.hits _ a _ b d s
      exact ⟨mem_union_left _ p.1,p.2⟩
    · exact (w.ne a b s).elim
    · exact (w.ne b a s.symm).elim
    exact ⟨mem_union_right _ a,(w.right.keys.hits _ a _ b d s).2⟩
  intro i h j g d s
  rcases mem_union.mp (mem_inter.mp h).1 with a|a <;>
    rcases mem_union.mp (mem_inter.mp g).1 with b|b
  · exact w.left.keys.group _ (mem_inter.mpr ⟨a,w.left.sub a⟩)
      _ (mem_inter.mpr ⟨b,w.left.sub b⟩) d s
  · exact (w.apart _ (w.left.sub a) _ b s).elim
  · exact (w.apart _ (w.left.sub b) _ a s.symm).elim
  exact w.right.keys.group _ (mem_inter.mpr ⟨a,a⟩) _ (mem_inter.mpr ⟨b,b⟩) d s

theorem Join.copy (d : i ∈ plus r (V ∪ J)) (b : j ∈ plus r (V ∪ J)) (h : i ≠ j)
    (q : Gate.family B i = Gate.family B j) :
    i ∈ V ∪ J ∧ j ∈ V ∪ J ∧ (e i).tier ≠ true ∧ (e i).area = (e j).area ∧
    Gate.incoming B i = Gate.incoming B j ∧ Gate.ink B i = Gate.ink B j := by
  rw [plus_union,mem_union] at d b
  rcases d with d|d <;> rcases b with b|b
  · obtain ⟨u,v,g⟩ := w.left.copies _ d _ b h q
    exact ⟨mem_union_left _ u,mem_union_left _ v,g⟩
  · exact (w.fresh _ d _ b q).elim
  · exact (w.fresh _ b _ d q.symm).elim
  obtain ⟨u,v,g⟩ := w.right.copies _ d _ b h q
  exact ⟨mem_union_right _ u,mem_union_right _ v,g⟩

theorem Join.off (a : i ∈ V) (d : j ∈ J) : Gate.gate B i (r j) = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  exact (w.sep _ (more (w.left.sub a)) _ (lift d)).not_ge (Gate.gate_iff.mp h).2.1.le

end NR15.Root.Display
