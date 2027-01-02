import NR15.Root.HallAbove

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

theorem star_ray (a : Yard K h S) (d : UnitStar h l T) (s : T ⊆ S)
    (p : m ∈ T) (n : m ≠ l) :
    Realizes K h T (axis F m) {l,m} (axis F l) := by
  have hm := (d.2 _).mp p
  have z := a.pin (s p)
  rw [hm] at z
  refine ⟨⟨insert_subset d.mem (singleton_subset_iff.mpr p),
    Path.one_choice d.1 hm n,⟨_,mem_insert_self ..⟩⟩,⟨⟨on_axis (mem_insert_self ..),?_⟩,
      by rw [axis_dot]; exact Pi.single_eq_of_ne n _,(unit_ray a.form l).ne,?_⟩⟩
  · intro i t
    rw [mulVec,dot_axis]
    rcases mem_insert.mp t with rfl|g
    · exact a.form.diagonal _
    rw [mem_singleton.mp g,a.form.entry,z,neg_zero]
  intro y r w
  rw [axis_dot] at w
  refine ⟨y l,Bay.singleton ?_⟩
  intro i u
  by_cases b : i = m
  · exact b.symm ▸ w
  exact r.1 _ (by simpa [b] using u)

def Role.tier : Role I F → Bool
  | .first .. => true
  | _ => false

def change (P V : Finset ℕ) (e : ℕ → Role I F) :=
  (P ∩ V).filter (fun j => (e j).tier)

theorem mem_change : j ∈ change P V e ↔ j ∈ P ∩ V ∧ (e j).tier = true := mem_filter

theorem unpack (u : (e j).tier = true) :
    ∃ T l f L p N, e j = .first T l f L p N := by
  cases q : e j <;> rw [q] at u
  all_goals first | contradiction | exact ⟨_,_,_,_,_,_,rfl⟩

theorem Valid_second (u : Valid K h ρ (e j)) (n : (e j).tier ≠ true) :
    ∃ T l m, e j = .second T l m := by
  cases q : e j <;> rw [q] at u n
  all_goals first | exact False.elim u | exact False.elim (n rfl) | exact ⟨_,_,_,rfl⟩

end NR15.Root.Hall
