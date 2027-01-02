import NR15.Root.DisplayJoinPanel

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

structure Layout (B : Gate.Board) (Y : Cards F) (t b : ℕ) : Prop extends Clock B t b where
  small : ∀ i ∈ Gate.rows B, key Y i ≤ i
  mono : ∀ i ∈ Gate.rows B, ∀ j ∈ Gate.rows B, i ≤ j → key Y i ≤ key Y j

variable (u : Layout B Y t b)
include u

theorem Layout.trim (p : Gate.Settled B D mask) : Layout (Gate.keep B mask) Y t b := by
  have d : Gate.rows (Gate.keep B mask) ⊆ Gate.rows B := fun _ h => p.mem h
  exact ⟨⟨u.short,u.valid,fun _ x => u.born _ (d x),fun _ x => u.stop _ (d x),
    fun _ x => u.family _ (Gate.col.mpr ⟨d (Gate.sub _ x),(Gate.col.mp x).2⟩)⟩,
    fun _ x => u.small _ (d x),fun _ x _ y => u.mono _ (d x) _ (d y)⟩

theorem Layout.steer (h : a < n) (q : Gate.sources B ≤ l) (G : Lamps) (s : Stack) :
    Layout (Display.steer (rotor B Y G l a n (tags Y s)))
      (record (rotor B Y G l a n (tags Y s))) a n := by
  let X := rotor B Y G l a n (tags Y s)
  have d {i : ℕ} (y : i ∈ Gate.rows (Display.steer X)) := Gate.existsAt_iff.mp (old_in y)
  refine ⟨⟨q,h,?_,?_,?_⟩,?_,?_⟩
  · intro i p
    rw [(route_names p).2.2.2.1]
    exact (d p).2.1
  · intro i p _
    exact (route_names p).2.2.2.2
  · intro i p
    have f := Gate.sub _ p
    rw [(route_names f).2.2.1]
    exact u.family _ (Gate.col.mpr ⟨(d f).1,(Gate.col.mp p).2⟩)
  · intro i p
    rw [(route_tag p).2.1]
    exact u.small _ (d p).1
  intro i p j v
  rw [(route_tag p).2.1,(route_tag v).2.1]
  exact u.mono _ (d p).1 _ (d v).1

end NR15.Root.Display
