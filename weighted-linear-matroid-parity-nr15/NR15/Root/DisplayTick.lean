import NR15.Root.DisplaySurvive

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

theorem Force.tick :
    change motor i = true ↔ i ∈ rewired T₀ e P V := by
  rw [ticked]
  constructor
  · rintro ⟨a,b⟩
    have c : isOld motor i = true := by
      have d := b
      simp only [Display.turn,Bool.and_eq_true] at d
      exact d.1.1.1
    rcases mem_plus.mp ((w.focus i).mp c) with d|⟨j,d,rfl⟩
    · exact (w.turn d).mp b
    by_cases q : r j = j
    · rw [q] at b ⊢; exact (w.turn d).mp b
    rw [w.relay_switch d q] at b
    cases b
  intro a
  have b := (w.light.turn w.toPassage.turn w.active).1 a
  exact ⟨w.size _ (more b),(w.turn b).mpr a⟩

theorem Force.here (d : i ∈ (rest)) : i ∈ Gate.rows (steer motor) := by
  rw [w.rows]; exact more d

theorem Force.proxy (d : i ∈ (rest)) : r i ∈ Gate.rows (steer motor) := by
  rw [w.rows]; exact lift d

theorem Force.v_eq : (V ∩ H) ∩ (rest) = (keepV) := by
  ext i
  constructor
  · intro p
    obtain ⟨d,c⟩ := mem_inter.mp p
    refine mem_inter.mpr ⟨?_,(mem_inter.mp d).2⟩
    exact (mem_union.mp (mem_inter.mp c).1).resolve_left
      (fun q => (mem_sdiff.mp (mem_sdiff.mp q).1).2 (mem_inter.mp d).1)
  intro p
  obtain ⟨a,b⟩ := mem_inter.mp p
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_retained.mp a).1,b⟩,
    mem_inter.mpr ⟨mem_union_right _ a,b⟩⟩

theorem Force.trim : Panel ι χ m z e (rest) (keepV) r B := by
  rw [← w.v_eq]
  exact w.panel.restrict inter_subset_right

theorem Force.keys : Keys V H e r (Gate.family B) := by
  have u := w.panel.keys
  refine ⟨fun i d p => ⟨(mem_inter.mp (u.fresh _ d p).1).1,(u.fresh _ d p).2⟩,?_,?_⟩
  · intro i d j f g b
    have a := u.hits _ d _ f g b
    exact ⟨(mem_inter.mp a.1).1,a.2⟩
  intro i d j f
  exact u.group _ (mem_inter.mpr ⟨d,(mem_inter.mp d).2⟩)
    _ (mem_inter.mpr ⟨f,(mem_inter.mp f).2⟩)

end NR15.Root.Display
