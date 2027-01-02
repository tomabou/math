import NR15.Root.DisplayJoinKeys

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

theorem Join.panel : Panel ι χ m z e (H ∪ J) (V ∪ J) r B := by
  have p := w.left
  have q := w.right
  refine ⟨w.places,?_,?_,fun i d => (mem_union.mp d).elim (p.out i) (q.out i),
    fun i d => (mem_union.mp d).elim (p.hue i) (q.hue i),
    fun i d => (mem_union.mp d).elim (p.proxy i) (q.proxy i),
    fun i d => (mem_union.mp d).elim (p.input i) (q.input i),
    fun i d => (mem_union.mp d).elim (p.echo i) (q.echo i),w.keys,
    fun i d j y => w.copy d y,?_,?_,fun i d => (mem_union.mp d).elim (p.feed i) (q.feed i),?_⟩
  · rw [plus_union]; exact union_subset p.active q.active
  · intro i d
    rw [mem_union]
    rcases mem_union.mp d with h|h
    · rw [p.transitAt i h,or_iff_left (fun b => (w.lt h b).false)]
    exact iff_of_true ((q.transitAt _ h).mpr h) (.inr h)
  · intro i d j y a b
    rcases mem_union.mp d with u|u <;> rcases mem_union.mp y with v|v
    · exact p.before _ u _ v a b
    · exact w.see _ u _ v
    · exact ((w.lt (p.sub v) u).not_ge a.le).elim
    exact q.before _ u _ v a b
  · intro i d j y a
    rcases mem_union.mp d with u|u <;> rcases mem_union.mp y with v|v
    · exact p.mask _ u _ v a
    · exact (w.apart _ u _ v a).elim
    · exact (w.apart _ (p.sub v) _ u a.symm).elim
    exact q.mask _ u _ v a
  intro i d j y a k h
  rcases mem_union.mp d with u|u <;> rcases mem_union.mp y with v|v
  · rcases mem_union.mp h with h|h
    · exact p.gateCopy _ u _ v a _ h
    rw [w.off u h,w.off v h]
  · exact (w.apart _ (p.sub u) _ v a).elim
  · exact (w.apart _ (p.sub v) _ u a.symm).elim
  rcases mem_union.mp h with h|h
  · rw [w.see _ h _ u,w.see _ h _ v]
  exact q.gateCopy _ u _ v a _ h

theorem Join.label (p : Labels ι χ m e H r B Y) (q : Labels ι χ m e J r B Y)
    (s : ∀ i ∈ H, ∀ j ∈ J, key Y i ≠ key Y j) :
    Labels ι χ m e (H ∪ J) r B Y := by
  refine ⟨fun i d => (mem_union.mp d).elim (p.tag i) (q.tag i),
    fun i d => (mem_union.mp d).elim (p.link i) (q.link i),
    fun i d => (mem_union.mp d).elim (p.echo i) (q.echo i),?_,
    fun i d => (mem_union.mp d).elim (p.ink i) (q.ink i),
    fun i d => (mem_union.mp d).elim (p.first i) (q.first i),
    fun i d => (mem_union.mp d).elim (p.second i) (q.second i),
    fun i d => (mem_union.mp d).elim (p.tone i) (q.tone i)⟩
  intro i d j y
  rcases mem_union.mp d with u|u <;> rcases mem_union.mp y with v|v
  · exact p.group _ u _ v
  · exact iff_of_false (s _ u _ v) (w.apart _ u _ v)
  · exact iff_of_false (Ne.symm (s _ v _ u)) (Ne.symm (w.apart _ v _ u))
  exact q.group _ u _ v

end NR15.Root.Display
