import NR53.ScanIds
import NR53.Squeeze

/-! A bridge between the scalar scan and finite labels. A caller can
use an already known output size, or take the returned counter. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {n k : ℕ} {f : ℕ → Bool} {a : Ids} {P : Selection n}

theorem Lists.labels (l : Lists f n a) (h : ∀ i : Fin n, i ∈ P ↔ f i.val) :
    ∃ g : Fin a.1 → Fin n, Labels P g ∧ ∀ i, (g i).val = a.2 i.val := by
  let g := fun i : Fin a.1 => (⟨a.2 i.val,(l.valid _ i.isLt).1⟩ : Fin n)
  refine ⟨g,⟨fun i j e => Fin.ext (l.inject _ i.isLt _ j.isLt (congrArg Fin.val e)),?_⟩,
    fun _ => rfl⟩
  intro x
  rw [h]
  constructor
  · intro t
    obtain ⟨j,hj,b⟩ := l.all _ x.isLt t
    exact ⟨⟨j,hj⟩,Fin.ext b⟩
  · rintro ⟨i,rfl⟩; exact (l.valid _ i.isLt).2

theorem Lists.named (l : Lists f n a) (h : ∀ i : Fin n, i ∈ P ↔ f i.val) (eq : P.card = k) :
    a.1 = k ∧ ∃ g : Fin k → Fin n, Labels P g ∧ ∀ i, (g i).val = a.2 i.val := by
  obtain ⟨g,u,t⟩ := l.labels h
  have e := u.card.symm.trans eq
  subst k
  rw [u.card]
  exact ⟨rfl,g,u,t⟩

end NR53
