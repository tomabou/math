import NR15.Root.PileBuild

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pile
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display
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

variable {d : Deck} {Q : Finset I} {a₁ : I}

def Armed (V H : Finset ℕ) (e : ℕ → Role I F) : Prop :=
  ∀ i ∈ V, (e i).tier ≠ true → i ∈ H

theorem second_of_equal (u : Raw K h ρ S U R V e)
    (p : i ∈ V) (q : j ∈ V) (x₀ : e i = .second Q x y)
    (y₀ : (e i).area = (e j).area) : ∃ a, e j = .second Q x a := by
  have c := u.same p q y₀
  rw [x₀] at c
  cases d : e j with
  | source _ => rw [d] at c; contradiction
  | first => rw [d] at c; contradiction
  | second A l w =>
    rw [d] at c
    simp [Role.region] at c
    rw [c.1,c.2]
    exact ⟨_,rfl⟩

theorem lit_armed (u : Illuminated K h ρ S U R V H e) : Armed V H e := by
  intro i p z
  obtain ⟨Q,l,f,d⟩ := Valid_second (u.valid _ p) z
  obtain ⟨j,y,q⟩ := u.awake _ p
  obtain ⟨a,c⟩ := second_of_equal (u.raw u.block) p (mem_inter.mp y).1 d q
  have h₀ : (e i).input = (e j).input := by rw [d,c];rfl
  by_contra n
  obtain ⟨k,v,m⟩ := u.light.lit _ y
  have g := u.light.quiet _ p n _ v
  simp only [logical,Tilt.col,patchRow,incoming,q,h₀] at g
  exact m g

structure Packed (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S U W : Finset I)
    (R V H : Finset ℕ) (e : ℕ → Role I F) (ι : I → ℕ) (χ : I → Bool) (m : ℕ)
    (r : ℕ → ℕ) (z : Notes F) (B : Gate.Board) (Y : Cards F) (t b : ℕ)
    (d : Deck) : Prop extends Shelf K h ρ S U W R V H e ι χ m r z B Y t b where
  deck : Stored d (key Y) (plus r (V ∩ H))
  armed : Armed V H e

theorem packed (w : Shelf K h ρ S U W R V H e ι χ m r z B Y t b) (u : Armed V H e)
    (a : Gate.rows B = plus r H) :
    Packed K h ρ S U W R V H e ι χ m r z B Y t b (rebuild B Y) := by
  refine ⟨w,?_,u⟩
  rw [← w.shot.panel.cols,←a,inter_eq_left.mpr (Gate.sub _)]
  exact rebuilt w.layout

end NR15.Root.Pile
