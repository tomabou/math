import NR15.Canopy.Interval
import NR53.PeelArchive
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canopy

open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader.Collect
open NR53.Branched NR53.Wedge NR53.Repair.Actual Old
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Fin m} {L : ℕ → Set (Fin n)} {J : ℕ → Set (Fin m)}
  {e : Fin m ↪ Fin n} {U V : Set (Fin n)}
open NR53.Phys.Reader
open NR53.Phys.Reader.Collect
open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {xs ys : List (Slip F (Fin n))} {P : ℕ → Set (Fin n)}
  {u v : List (Set (Fin n))}

def Names (L : ℕ → Set (Fin n)) : List (Set (Fin n)) → Prop
  | [] => True
  | a :: x => L x.length = a ∧ Names L x

theorem names_read (a : Read (orderTag n f) 0 xs) :
    Names (Old.area n f) (xs.map Slip.domain) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [Read,Nat.zero_add] at a
    rw [List.map_cons,Names,List.length_map]
    exact ⟨Set.ext a.1.area,ih a.2⟩

theorem Names.contains (h : Names L u) (t : k < u.length) : L k ∈ u := by
  induction u with
  | nil => simp at t
  | cons x xs ih =>
    rw [Names] at h
    rw [List.length_cons] at t
    rcases (Nat.le_of_lt_succ t).eq_or_lt with rfl|e
    · exact List.mem_cons.mpr (Or.inl h.1)
    exact List.mem_cons_of_mem _ (ih h.2 e)

theorem Names.lists (h : Names L u) (t : U ∈ u) : ∃ k < u.length, L k = U := by
  induction u with
  | nil => simp at t
  | cons x xs ih =>
    rw [Names] at h
    rcases List.mem_cons.mp t with rfl|e
    · exact ⟨xs.length,Nat.lt_succ_self _,h.1⟩
    obtain ⟨k,t,a⟩ := ih h.2 e
    exact ⟨k,Nat.lt_succ_of_lt t,a⟩

theorem placement (hu : Names L u) (hv : Names P v) (q : v.Sublist u) :
    ∃ f : ℕ → ℕ, (∀ i < v.length, f i < u.length) ∧ (∀ i < v.length, L (f i) = P i) ∧
      (∀ i j, i < j → j < v.length → f i < f j) := by
  induction q with
  | slnil => exact ⟨id,by simp,by simp,by simp⟩
  | @cons x y a _ ih =>
    obtain ⟨f,w,e,m⟩ := ih hu.2 hv
    exact ⟨f,fun _ h => Nat.lt_succ_of_lt (w _ h),e,m⟩
  | @cons_cons x y a _ ih =>
    rw [Names] at hu hv
    obtain ⟨f,w,e,m⟩ := ih hu.2 hv.2
    simp only [List.length_cons]
    refine ⟨fun i => if i = x.length then y.length else f i,?_,?_,?_⟩
    · intro i g
      dsimp only; split
      · exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (w i (by omega))
    · intro i g
      dsimp only; split
      · subst i;exact hu.1.trans hv.1.symm
      exact e _ (by omega)
    intro i j t t'
    dsimp only; rw [ite_eq_right (show i ≠ x.length by omega)]
    split
    · exact w _ (by omega)
    exact m _ _ t (by omega)


end NR15.Canopy
