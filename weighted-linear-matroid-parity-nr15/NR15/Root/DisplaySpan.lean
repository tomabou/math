import NR15.Root.DisplayCoherent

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

structure Span (B : Gate.Board) (Y : Cards F) (z : Notes F)
    (C : Gate.Board) (Y' : Cards F) (z' : Notes F) (t m : ℕ) : Prop
    extends Future B Y C Y' t where
  credit : Credit z z' (m+Gate.extent B)
  short : Gate.sources B ≤ Gate.extent B
  fresh : ∀ i ∈ Gate.cols B, ∀ j ∈ Gate.cols C, j ∉ Gate.cols B →
    Gate.family C i ≠ Gate.family C j

theorem Span.refl (h : Gate.sources B ≤ Gate.extent B) (Y : Cards F)
    (z : Notes F) (t m : ℕ) : Span B Y z B Y z t m :=
  ⟨.refl ..,.refl,h,fun _ _ _ d n => (n d).elim⟩

variable (u₀ : Span B Y z C Y' z' t m)
include u₀

theorem Span.cols : Gate.cols B ⊆ Gate.cols C := by
  intro i p
  rw [Gate.col,u₀.cut]
  exact ⟨u₀.active (Gate.sub _ p),(Gate.col.mp p).2⟩

theorem Span.bound_next : Gate.sources C ≤ Gate.extent C :=
  u₀.cut.le.trans (u₀.short.trans u₀.bound)

theorem Span.low_col (d : i ∈ Gate.cols C) (p : i < Gate.extent B) : i ∈ Gate.cols B := by
  rw [Gate.col,u₀.cut] at d
  exact Gate.col.mpr ⟨u₀.low _ d.1 p,d.2⟩

theorem Span.trans (u₁ : Span C Y' z' B' Y₀ z₀ n m) (l : t ≤ n) :
    Span B Y z B' Y₀ z₀ t m := by
  refine ⟨u₀.toFuture.trans u₁.toFuture l,
    u₀.credit.trans u₁.credit (Nat.add_le_add_left u₀.bound _),u₀.short,?_⟩
  intro i d j y p
  have a := u₀.cols d
  by_cases w : j ∈ Gate.cols C
  · rw [u₁.family _ (Gate.sub _ a),u₁.family _ (Gate.sub _ w)]
    exact u₀.fresh i d j w p
  exact u₁.fresh i a j y w

theorem Span.old_axis (d : j ∈ Gate.cols B) (a : i ∈ Gate.rows B) (D : Port.Factors F) :
    Gate.axis C D j i = Gate.axis B D j i := by
  rw [Gate.axis,Gate.axis,u₀.gate _ (Gate.sub _ d) _ a,
    Gate.outgoing,Gate.outgoing,Gate.incoming,Gate.incoming,u₀.names _ a,
    u₀.names _ (Gate.sub _ d)]

theorem Span.old_ink (d : i ∈ Gate.cols B) : Gate.ink C i = Gate.ink B i := by
  rw [Gate.ink,Gate.ink,u₀.names _ (Gate.sub _ d)]

theorem Span.old_hue (d : i ∈ Gate.rows B) : Gate.hue C i = Gate.hue B i := by
  rw [Gate.hue,Gate.hue,u₀.names _ d]

end NR15.Root.Display
