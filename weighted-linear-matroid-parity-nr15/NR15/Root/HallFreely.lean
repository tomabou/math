import NR15.Root.HallHold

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

theorem Ok.freely (s : j ∈ V) (d : Free e P j) (r : i ∈ R)
    (g : Flush K (mass e t P) B Z) (m : out e i ∈ Z) (n : (e j).area ⊆ Z)
    (p : Yard B h (e j).area) :
    logical B e (incoming e) j i =
      act P i (echo K e t P i) (logical K e (incoming e) j) := by
  have u := (w.contains (w.sub s)).trans n
  rcases w.equalArea r (w.sub s) with t|t
  · exact w.free_update s d r t g m u
  have l (K : Matrix I I F) : logical K e (incoming e) j i = 0 := by
    rw [logical,Tilt.col,patchRow,ite_eq_left t,zero_dotProduct]
  have a := w.sees s
  rw [l B]
  exact (w.program.zero w.selection (w.free_quiet s d a)
    (fun _ p => w.free_read s d p) (g.at_axis m) (a.1.mono u)
    (echo_mark P) (w.interior s d r t g n p).symm (l K)).symm

theorem Ok.socket_input (s : j ∈ P ∩ V) (d : (e j).tier ≠ true)
    (z : Socket K l (out e j)) : Bay.Quiet K P (domain e) (weight e) t (axis F l) := by
  have v := (mem_inter.mp s).2
  have p := (mem_inter.mp s).1
  obtain ⟨T,m,k,r⟩ := Valid_second (w.valid _ v) d
  refine ⟨?_,?_⟩
  · intro α
    rw [mulVec,dot_axis,z.col,ite_eq_right]
    exact fun c => w.freed _ (mem_union_left _ (w.bounded _ v (c.symm ▸ w.atPin (w.sub v))))
  intro i q x u
  have a : x (out e j) = 0 := by
    by_cases c : i = j
    · subst i
      have y := u.2
      rw [weight,r] at y
      change axis F k ⬝ᵥ x = 0 at y
      rw [axis_dot] at y
      rw [out,r]; exact y
    exact u.1 _ (fun e => disjoint_left.mp (w.apart_at _ q _ p c)
      (w.contains (w.best.sub q) e) (w.atPin (w.sub v)))
  rw [Hollow.link,w.yard.form.skew,axis_dot,z.at_row,a,neg_zero]

end NR15.Root.Hall
