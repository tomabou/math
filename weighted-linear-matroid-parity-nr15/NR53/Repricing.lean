import NR53.Passage
import NR53.PairWord

/-! Deferred insertion of original pairs. The semantics includes
all sets of later pairs, so it can be reused for the next insertion. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reprice
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F K : Type} [Field F] {n : ℕ}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P Q : H → FamilyOut F (Fin n)} {p s : Fin n → ℤ}
  {A : Finset K} {k : K} {i j : Fin n} {w : ℤ}

structure Task (K : Type) (n : ℕ) where
  place : (K × Bool) ≃ Fin n
  toll : K → ℤ
  even : ∀ k, toll k % 2 = 0
  viable : Finset K → Prop

namespace Task
variable (t : Task K n)

def fst (k) := t.place (k,false)
def snd (k) := t.place (k,true)
def name (i : Fin n) := (t.place.symm i).1

theorem diff (k) : t.fst k ≠ t.snd k := by simp [fst,snd]
@[simp] theorem left (k) : t.name (t.fst k) = k := by simp [name,fst]
@[simp] theorem right (k) : t.name (t.snd k) = k := by simp [name,snd]

theorem ends (i) : t.fst (t.name i) = i ∨ t.snd (t.name i) = i := by
  obtain ⟨⟨k,b⟩,rfl⟩ := t.place.surjective i
  cases b <;> simp [name,fst,snd]

theorem pairs (i) (e : t.name i = k) : i = t.fst k ∨ i = t.snd k := by
  rw [← e]; exact (t.ends i).imp Eq.symm Eq.symm

end Task
end NR53.Reprice
