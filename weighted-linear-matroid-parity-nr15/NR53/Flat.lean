import NR53.FrontMany
import NR53.ZeroSlack

/-! From an adjacent-pair bipartite array to the abstract shared
pivot model, with a separate source on the small side. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Skew Skew.Hubs Matrix Finset
variable {U F : Type} [Field F] {n : ℕ} {x : Data F} {e : U × Bool ≃ Fin n}

structure Flat (x : Data F) (e : U × Bool ≃ Fin n) : Prop where
  length : x.1.1 = n
  bound : x.1.2 ≤ n
  zero : ∀ i j : Fin n, i.val < x.1.2 → j.val < x.1.2 → edge x i j = 0
  mono : ∀ i : Fin n, x.2.2.2 i ≠ 0 → i.val < x.1.2
  addr : ∀ i : U × Bool, x.2.1 (e i).val = (e (i.1,true)).val

namespace Flat
variable (d : Flat x e)

def matrix (x : Data F) (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => edge x i j

include d in
theorem alternating : Alt (matrix x n) := by
  apply Wedge.alt_of_entries
  · intro i
    change edge x i i = 0
    by_cases h : i.val < x.1.2
    · exact d.zero i i h h
    · simp [edge,h]
  · intro i j
    change edge x i j = -edge x j i
    by_cases a : i.val < x.1.2
    · by_cases b : j.val < x.1.2
      · rw [d.zero i j a b,d.zero j i b a,neg_zero]
      · simp [edge,a,b]
    · by_cases b : j.val < x.1.2 <;> simp [edge,a,b]

def family (d : Flat x e) : Family F (Fin n) U where
  B := matrix x n
  c := fun i => x.2.2.2 i
  J := fun j => biv (axis F (e (j,false))) (axis F (e (j,true)))
  form := d.alternating
  dir := fun _ => ⟨_,_,rfl⟩

def hubs (d : Flat x e) : Hubs d.family U where
  ofAxis i := (e.symm i).1
  hub j := e (j,true)
  tip j := e (j,false)
  own := fun i => by simp
  diff := fun i => by simp
  cover := by
    intro i
    obtain ⟨⟨j,(_|_)⟩,rfl⟩ := e.surjective i
    · exact Or.inr ⟨j,rfl⟩
    · left; simp
  exists_tip := fun j => ⟨j,by simp⟩
  direction := fun j => by simp [family]

theorem port [Fintype U] (Q : Finset U) (i : Ports Q) :
    d.hubs.port Q i = e (i.1.val,i.2) := by
  rcases i with ⟨j,(_|_)⟩ <;> simp [Hubs.port,Hubs.tag,hubs]

theorem input : InputOK d.hubs x := by
  refine ⟨d.length,d.bound,?_,fun _ _ => rfl,fun _ => rfl,?_,true,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simpa [hubs] using d.addr j
  · intro i j o
    change edge x i j ≠ 0 at o
    by_cases a : i.val < x.1.2
    · have b : ¬j.val < x.1.2 := fun v => o (d.zero i j a v)
      simp [side,a,b]
    · have b : j.val < x.1.2 := by by_contra h; exact o (by simp [edge,a,h])
      simp [side,a,b]
  · intro i a
    simp [side,d.mono i a]

end Flat
end NR53.Front
