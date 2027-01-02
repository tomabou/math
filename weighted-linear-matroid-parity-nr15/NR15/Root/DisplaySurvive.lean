import NR15.Root.DisplayForce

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

theorem Force.living (d : i ∈ H) :
    i ∈ survivors T₀ e P R V ↔ Free e P i ∨ i ∈ rewired T₀ e P V := by
  constructor
  · intro u
    rcases mem_union.mp u with v|v
    · exact .inl (source_post (w:=w.toFile) w.best.sub v).1
    exact or_iff_not_imp_left.mpr fun h => mem_rewired.mpr ⟨v,h⟩
  rintro (f|u)
  · by_cases a : i ∈ V
    · exact mem_union_right _ (mem_retained.mpr ⟨a,.inl f⟩)
    have h := w.light.sub d
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h,a⟩,fun p =>
      w.toFile.distinct h h (f _ p) rfl⟩)
  exact mem_union_right _ (mem_rewired.mp u).1

theorem Force.survive (d : i ∈ H) : i ∈ Gate.rows (steer motor) ↔ i ∈ (rest) := by
  rw [in_steer,mem_inter,and_iff_left d,show (motor).2.1.1 = l from rfl,and_iff_right (w.size i (more d)),hold,Bool.or_eq_true,
    Bool.and_eq_true,w.touch d,and_iff_right rfl,w.living d,w.turn d]
  simp only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,w.hit d,not_not]

theorem Force.relay_switch (d : i ∈ H) (p : r i ≠ i) : Display.turn motor (r i) = false := by
  have u : arm motor (r i) = false :=
    decide_eq_false (by change ¬kind Y (r i) = 2; rw [show kind Y (r i) = 3 from (w.label.echo _ d p).1]; decide)
  simp [Display.turn,u]

theorem Force.relay (d : i ∈ H) (p : r i ≠ i) :
    r i ∈ Gate.rows (steer motor) ↔ i ∈ (rest) := by
  have u : isOld motor (r i) = true := (w.focus _).mpr (lift d)
  have q : used motor (r i) = used motor i := congrArg (Display.tags Y s) (w.label.echo _ d p).2
  have y : arm motor i ≠ true := fun t => ((w.tags d).mp t).2 (w.panel.keys.fresh _ d p).2
  have t : Display.turn motor i = false := by simp [Display.turn,Bool.eq_false_iff.mpr y]
  rw [← w.survive d,in_steer,in_steer,show (motor).2.1.1 = l from rfl,and_iff_right (w.size _ (lift d)),
    and_iff_right (w.size _ (more d)),hold,hold,q,w.relay_switch d p,t,u,w.touch d]

theorem Force.rows : Gate.rows (steer motor) = plus r (rest) := by
  ext i
  constructor
  · intro b
    have f := (w.focus i).mp (old_in b)
    rcases mem_plus.mp f with a|⟨j,h,rfl⟩
    · exact more ((w.survive a).mp b)
    by_cases q : r j = j
    · rw [q] at b ⊢; exact more ((w.survive h).mp b)
    exact lift ((w.relay h q).mp b)
  intro u
  rcases mem_plus.mp u with a|⟨j,h,rfl⟩
  · exact (w.survive (mem_inter.mp a).2).mpr a
  by_cases q : r j = j
  · rw [q]; exact (w.survive (mem_inter.mp h).2).mpr h
  exact (w.relay (mem_inter.mp h).2 q).mpr h

end NR15.Root.Display
