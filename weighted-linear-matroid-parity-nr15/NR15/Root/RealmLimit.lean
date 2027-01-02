import NR15.Root.RealmEnd

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [DecidableEq F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
  {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}
variable (w : Terminal K rank o a S D h W R V e i)
include w

theorem Terminal.last_tip (p : x ∈ D) (n : x ≠ pivot I o a i) :
    ∃ b, x = tip I b i := by
  have a₀ := (w.last.2 _).mp p
  obtain ⟨j,b,rfl⟩ := w.realm.left (mem_union_right _ p) (by rwa [a₀])
  obtain rfl := pivot_eq.mp ((w.realm.atTip (mem_union_right _ p)).1.symm.trans a₀)
  exact ⟨_,rfl⟩

theorem Terminal.iff_tip (p : tip I b j ∈ S ∪ D) :
    tip I b j ∈ D ↔ j = i := by rw [w.last.2,(w.realm.atTip p).1,pivot_eq]

theorem Terminal.limit (m : extra I o a b ⊆ S ∪ D) (q : a i ≠ b i) :
    extra I o a b ∩ D = {pivot I o a i,tip I b i} := by
  have t := extra_tip (o:=o) (I:=I) q
  have d := (w.iff_tip (m t)).mpr rfl
  obtain ⟨l,_,_,g⟩ := w.last.subset (w.realm.choice m)
    (show (extra I o a b ∩ D).Nonempty from ⟨_,mem_inter.mpr ⟨t,d⟩⟩)
  have z := mem_insert.mp (g ▸ mem_inter.mpr ⟨t,d⟩ : tip I b i ∈ ({pivot I o a i,l} : Finset _))
  rw [← mem_singleton.mp (z.resolve_left tip_pivot)] at g
  exact g

theorem Terminal.omitted (m : extra I o a b ⊆ S ∪ D) (q : a i = b i) :
    extra I o a b ⊆ S := by
  intro x p
  refine (mem_union.mp (m p)).resolve_right ?_
  intro y
  obtain ⟨j,n,rfl|rfl⟩ := mem_extra.mp p
  · have r := m (extra_pivot n)
    have e := pivot_eq.mp ((w.realm.atPivot r).1.symm.trans ((w.last.2 _).mp y))
    exact n (e.symm ▸ q)
  have e := (w.iff_tip (m p)).mp y
  exact n (e.symm ▸ q)

theorem Terminal.attempt (m : extra I o a b ⊆ S ∪ D) (q : a i ≠ b i) :
    next o a b Z = Hall.attempt (extra I o a b ∩ S) (namesOf Y Z) (pair (pivot I o a i) (tip I b i)) := by
  rw [next_eq,Hall.attempt,pair_set,← w.limit m q]
  ext x
  have a := fun p : x ∈ extra I o a b => mem_union.mp (m p)
  simp only [mem_union,mem_inter]
  tauto

end NR15.Root.Board
