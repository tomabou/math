import NR15.Root.HallBack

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

def Free (e : ℕ → Role I F) (P : Finset ℕ) (i : ℕ) :=
  ∀ j ∈ P, Disjoint (e i).area (e j).area

theorem Free.keep (w : Free e P i) (s : (e i).area = (e j).area) : Free e P j :=
  fun k p => s ▸ w _ p

variable {E J D H : Finset ℕ} (w : Ok K h ρ S U R V e t P)
include w

theorem Ok.free_safe (r : i ∈ R) (a : Free e P i) : Safe e P V i := by
  intro j m d
  exact False.elim (w.toFile.distinct r (w.sub (mem_inter.mp m).2) (a _ (mem_inter.mp m).1) d)

theorem Ok.free_quiet (s : i ∈ V) (d : Free e P i) (m : Unseen (domain e i) (weight e i) y) :
    Bay.Quiet K P (domain e) (weight e) t y := by
  refine ⟨fun α => w.bound _ s α _ m,?_⟩
  intro j v x q
  have z := (d j v).symm
  exact w.wall (w.best.sub v) (w.sub s)
    (fun a => w.toFile.distinct (w.best.sub v) (w.sub s) z (by rw [a])) z q m

theorem Ok.free_read (s : j ∈ V) (d : Free e P j) (i₀ : i ∈ P) :
    (K *ᵥ incoming e j) (out e i) = logical K e (incoming e) j i :=
  (w.entry (w.best.sub i₀) (w.sub s) (d i i₀).symm).symm

theorem Ok.free_update (s : j ∈ V) (d : Free e P j) (r : i ∈ R)
    (u : Disjoint (e i).area (e j).area)
    (g : Flush K (mass e t P) B Z) (m : out e i ∈ Z) (n : domain e j ⊆ Z) :
    logical B e (incoming e) j i =
      act P i (echo K e t P i) (logical K e (incoming e) j) := by
  have v := w.sees s
  have h : Hollow.link K (axis F (out e i)) (incoming e j) = logical K e (incoming e) j i :=
    by rw [Hollow.link,axis_dot,w.entry r (w.sub s) u]
  have a := w.program.updated w.selection (w.free_quiet s d v) (fun _ t => w.free_read s d t)
    (g.at_axis m) (v.1.mono n) (echo_mark P) h
  rw [Hollow.link,axis_dot] at a
  rw [logical,Tilt.col,patchRow,ite_eq_right (w.toFile.distinct r (w.sub s) u)]
  exact a

end NR15.Root.Hall
