import NR15.Root.HallEcho

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ} (w : Ok K h ρ S U R V e t P)
include w

theorem Ok.no_signal (p : motion K R V e t P E C) (g : Flush K (mass e t P) B Z)
    (r : arrived K R V e t P C i) (u₀ : Safe e P V i) (m : out e i ∈ Z)
    (j₀ : j ∈ P ∩ V) (ep : e j = .first T l f L u N)
    (q : Weak h ρ u.2 X) (x : Live h T X) (n : X ≠ u.2) :
    ¬ Hit K X f (Tilt.probe (patchRow K e j) (insert i P)
      (Function.update (-(echo K e t P i)) i 1)) := by
  have z := w.valid _ (mem_inter.mp j₀).2
  have a := w.bounded _ (mem_inter.mp j₀).2
  rw [ep] at z a
  have b := w.brand w.best j₀ ep
  have d := Pivot.quiet p r (w.transfer p g r u₀ m) (mem_inter.mp j₀).1
  intro t
  obtain ⟨y,v,o⟩ := t.ray ((w.yard.sub a z.1.1).flat x)
  exact n (b.leading (b.lead.lost (insert_subset r.row.1 w.best.sub) d) q ⟨y,⟨x,v⟩,o⟩).1

theorem Ok.marked (g : Flush K (mass e t P) B Z)
    (r : arrived K R V e t P C i) (u₀ : Safe e P V i) (m : out e i ∈ Z)
    (j₀ : j ∈ P ∩ V) (ep : e j = .first T l f L u N) (s : Q ⊆ X)
    (c : Bay.Wing K P (domain e) (chosen e) (weight e) t j X)
    (jaw : Rad K (chosen e j ∪ Q) y) (o : weight e j ⬝ᵥ y = 0) :
    emits K (axis F (out e i) + shiftAt K (mass e t P) (out e i)) ⬝ᵥ y =
    Tilt.probe (patchRow K e j) (insert i P)
      (Function.update (-(echo K e t P i)) i 1) ⬝ᵥ y := by
  apply Hollow.tap _ (g.at_axis m).paid _ (echo_mark P) r.row.2
  · refine w.program.wide w.selection c s jaw o ?_ ?_
    · simp [Tilt.col,patchRow]
    intro k z n
    exact (w.entry (v:=fun _ => y) (w.best.sub z) (w.sub (mem_inter.mp j₀).2)
      (w.apart_at _ z _ (mem_inter.mp j₀).1 n)).symm
  · have z : (e i).area ≠ (e j).area := fun h => u₀ _ j₀ h (by rw [ep]; rfl)
    rw [Hollow.link,axis_dot,Tilt.col,patchRow,ite_eq_right z]
    rfl

end NR15.Root.Hall
