import NR15.Root.DisplayMarks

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

variable {Y : Cards F} {s : Stack}
def tags (Y : Cards F) (s : Stack) :=
  Board.paintAll (fun j => (true,key Y (s.2 j),true)) (fun _ => false) s.1

theorem quick_tags :
    Quick F (fun x : Cards F × Stack => x.2.1) (fun x => tags x.1 x.2) :=
  Board.quick_paint (show Fixed F (fun x : Cards F × Stack => x.2.1) by circuit) (show Fixed F (fun _ : Cards F × Stack => fun _ : ℕ => false) by circuit)
    (f:=fun (x : Cards F × Stack) (j : ℕ) => (true,key x.1 (x.2.2 j),true)) (by circuit)

theorem tags_iff (x : Stack.Lists s P) :
    tags Y s k = true ↔ ∃ i ∈ P, key Y i = k := by
  constructor
  · intro t
    by_contra b
    have n : tags Y s k = false := by
      apply Board.paint_hit _ (.inl rfl)
      intro i p _ u
      exact (b ⟨_,x.get p,u⟩).elim
    exact Bool.false_ne_true (n.symm.trans t)
  rintro ⟨i,p,rfl⟩
  obtain ⟨j,d,rfl⟩ := x.exists p
  exact Board.paint_hit (fun _ _ _ _ => rfl) (.inr ⟨j,d,rfl,rfl⟩)

variable (f₀ : File K h ρ S U R V e)
    (u₀ : Labels ι χ m e H r B Y)
    (d : Stack.Lists s P) (k₀ : P ⊆ H) (l₀ : H ⊆ R)
include f₀ u₀ d k₀ l₀

theorem touched_iff (x : i ∈ H) :
    tags Y s (key Y i) = true ↔ ¬Free e P i := by
  rw [tags_iff d]
  constructor
  · rintro ⟨j,m,v⟩ a
    exact f₀.distinct (l₀ x) (l₀ (k₀ m)) (a j m) ((u₀.group _ x _ (k₀ m)).mp v.symm)
  intro a
  by_contra p
  apply a
  intro j t
  exact (f₀.equalArea (l₀ x) (l₀ (k₀ t))).resolve_right fun g =>
      p ⟨j,t,(u₀.group _ (k₀ t) _ x).mpr g.symm⟩

end NR15.Root.Display
