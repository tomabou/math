import NR15.Handoff.Move

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}


def See (b : ℕ) (S : Set (Fin n)) (g : Fin n → Fin n) (K : Matrix (Fin n) (Fin n) F)
    (A : Grid F) := ∀ i ∈ S, ∀ j ∈ S, i.val < b → g i ≠ g j → A i.val j.val = K i j

structure Advance (S C : Set (Fin n)) (g g' : Fin n → Fin n)
    (G : Matrix (Fin n) (Fin n) F) : Prop where
  part : C ⊆ S
  before : Inside C g
  after : Inside C g'
  idle : ∀ i ∉ C, g' i = g i
  fixed : Stays C G

theorem Stays.col (q : Stays C G) (K : Matrix (Fin n) (Fin n) F) (e : j ∉ C) :
    transport G K i j = (G *ᵥ fun u => K u j) i := by
  rw [transport,Matrix.mul_apply]
  simp only [transpose_apply,q.1 _ e,one_apply]
  simp [mul_ite,Matrix.mul_apply,mulVec,dotProduct]

namespace Advance
variable (q : Advance S C g g' G)
include q

theorem correct (w : i ∈ S) (v : j ∉ C) (t : g' i ≠ g' j)
    (e : ∀ a ∈ S, g a ≠ g j → x a = K a j) :
    (G *ᵥ x) i = transport G K i j := by
  rw [q.fixed.col K v]
  by_cases k : i ∈ C
  · exact q.fixed.agree k fun a s => e _ (q.part s) fun h => v ((q.before _ _ h).mp s)
  rw [q.fixed.outside k,q.fixed.outside k]
  apply e _ w
  rwa [q.idle _ k,q.idle _ v] at t

theorem correct' (w : i ∈ S) (v : j ∉ C) (t : g' i ≠ g' j)
    (e : ∀ a ∈ S, g a ≠ g j → x a = K j a) :
    (G *ᵥ x) i = transport G K j i := by
  have h := q.correct (K:=Kᵀ) w v t e
  rw [show transport G Kᵀ = (transport G K)ᵀ by
    rw [transport,transport,transpose_mul,transpose_transpose,transpose_mul,Matrix.mul_assoc]] at h
  exact h

end Advance


end NR15.Handoff
