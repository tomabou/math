import NR15.Root.HallFreely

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

theorem Ok.socket_axis (s : j ∈ P ∩ V) (d : (e j).tier ≠ true) :
    out e j ∈ mass e t P := by
  apply Bay.sub_whole (mem_inter.mp s).1
  rw [w.picked.same _ s d]
  by_contra n
  have h := (w.ends (w.sub (mem_inter.mp s).2)).on _ n
  simp [axis] at h

theorem Ok.socket_read (s : j ∈ P ∩ V) (z : Socket K l (out e j))
    (r : k ∈ P) : (K *ᵥ axis F l) (out e k) = (Pi.single j (-1) : Col F) k := by
  rw [mulVec,dot_axis,z.col]
  by_cases p : k = j
  · simp [p]
  have n : out e k ≠ out e j := fun u =>
    disjoint_left.mp (w.apart_at _ r _ (mem_inter.mp s).1 p) (w.atPin (w.best.sub r))
      (u.symm ▸ w.atPin (w.sub (mem_inter.mp s).2))
  rw [ite_eq_right n,Pi.single_eq_of_ne p]


theorem Ok.socket_change (s : j ∈ P ∩ V) (d : (e j).tier ≠ true)
    (z : Socket K l (out e j)) (g : Flush K (mass e t P) B Z)
    (m : out e i ∈ Z) (n : l ∈ Z) :
    B (out e i) l = act P i (echo K e t P i) (Pi.single j (-1)) := by
  have a : out e i ≠ out e j := fun c =>
    disjoint_left.mp g.elim.away (w.socket_axis s d) (c ▸ m)
  have b : i ≠ j := fun c => a (by rw [c])
  have y : Hollow.link K (axis F (out e i)) (axis F l) = (Pi.single j (-1) : Col F) i := by
    rw [Hollow.link,axis_dot,mulVec,dot_axis,z.col,ite_eq_right a,Pi.single_eq_of_ne b]
  have p := w.program.updated w.selection (w.socket_input s d z) (fun _ m => w.socket_read s z m)
    (g.at_axis m) (on_axis n) (echo_mark P) y
  rwa [Hollow.link,axis_dot,mulVec,dot_axis] at p

end NR15.Root.Hall
