import NR15.Meter.Debit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pursuit

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}

def Lead (x : Source F n) (a : Bank.Old F n) (S : Set (Fin n)) (i : Fin n) :=
  Eligible x.scale x.hit a S (Mouth.mass x.scale S) i

def Done (x : Source F n) (a : Bank.Old F n) (S : Set (Fin n)) :=
  ∀ i, ¬Lead x a S i

def Width (p : Mouth.Scale) (S E : Set (Fin n)) :=
  E ⊆ S ∧ 3*Mouth.mass p S < 4*Mouth.mass p E

theorem Width.cross (u : Width p S E) (v : Width p S U) : ∃ j ∈ E, j ∈ U := by
  by_contra! h
  have f : Disjoint E.toFinset U.toFinset :=
    Finset.disjoint_left.mpr fun j e w => h j (Set.mem_toFinset.mp e) (Set.mem_toFinset.mp w)
  have e : Mouth.mass p (E ∪ U) = Mouth.mass p E + Mouth.mass p U := by
    rw [Mouth.mass,Set.toFinset_union,Finset.sum_union f]
    rfl
  have w : Mouth.mass p (E ∪ U) ≤ Mouth.mass p S :=
    Mouth.monotone (Set.union_subset u.1 v.1)
  have a := v.2
  have b := u.2
  omega

theorem width (u : Handoff.Inside S a.owner) (l : Lead x a S i) :
    Width x.scale S (cell a i) :=
  ⟨fun j m => (u j i m).mpr l.selected,l.next⟩

theorem passage (u : Handoff.Inside S a.owner) (s : Meter.Step x a a₁ (book i₀) i) :
    Handoff.Inside S a₁.owner :=
  fun i j m => u _ _ (s.refine m)

theorem close (u : Handoff.Inside S a.owner) (l : Lead x a S i)
    (s : Meter.Step x a a₁ (book i₀) i) (v : Lead x a₁ S j) :
    cell a₁ j ⊆ cell a i := by
  obtain ⟨b,h,m⟩ := (width u l).cross (width (passage u s) v)
  intro r y
  exact (s.region r b (Eq.trans (show a₁.owner r = a₁.owner j from y)
    (show a₁.owner b = a₁.owner j from m).symm)).mpr h

end NR15.Pursuit
