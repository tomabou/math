import LDMI.Reindex

/-! Implementing a public twist by pendant vertices. The first public slot
is always the choice slot and the last is the reserved mandatory slot.
Relabeling interchanges these two exactly on the adjusted twist. -/

open Finset Sum
open scoped symmDiff
namespace LDMI

abbrev Side (E X : Type*) := (E ⊕ X) ⊕ E

namespace Side
variable {K E X : Type*} [Field K] [DecidableEq E] [DecidableEq X]
  [Fintype E] [Fintype X] {A : Mat (E ⊕ X) K}

def pend (A : Mat (E ⊕ X) K) : Mat (Side E X) K
  | .inl i, .inl j => A i j
  | .inl i, .inr e => if i = .inl e then 1 else 0
  | .inr e, .inl i => if i = .inl e then -1 else 0
  | .inr _, .inr _ => 0

def turn (U : Finset E) : Side E X → Side E X
  | .inl (.inl e) => if e ∈ U then .inr e else .inl (.inl e)
  | .inl (.inr x) => .inl (.inr x)
  | .inr e => if e ∈ U then .inl (.inl e) else .inr e

def mat (A : Mat (E ⊕ X) K) (U : Finset E) : Mat (Side E X) K :=
  fun i j => pend A (turn U i) (turn U j)

def pick (Y : Finset E) (R : Finset X) (U : Finset E) :=
  (Y.disjSum R).disjSum U

omit [Fintype E] [Fintype X] in
theorem pend_alt (a : Alt A) : Alt (pend A) where
  diag i := by cases i <;> simp [pend,a.diag]
  skew i j := by
    cases i <;> cases j
    · exact a.skew _ _
    · simp only [pend]; split <;> simp
    · simp only [pend]; split <;> simp
    · simp [pend]

omit [Fintype E] [Fintype X] in
theorem alt (a : Alt A) (U : Finset E) : Alt (mat A U) :=
  ⟨fun _ => (pend_alt a).diag _, fun _ _ => (pend_alt a).skew _ _⟩

omit [Fintype E] [Fintype X] [DecidableEq X] in
theorem turn_inv (U : Finset E) : Function.Involutive (turn (X := X) U) := by
  rintro ((e|x)|e)
  · by_cases h : e ∈ U <;> simp [turn,h]
  · rfl
  · by_cases h : e ∈ U <;> simp [turn,h]

omit [Fintype E] [Fintype X] in
theorem image_turn (Y : Finset E) (R : Finset X) (U : Finset E) :
    (pick Y R U).image (turn U) = pick (U ∪ Y) R (U ∩ Y) := by
  ext i
  have e : i ∈ (pick Y R U).image (turn U) ↔ turn U i ∈ pick Y R U := by
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      rwa [turn_inv]
    · intro h
      exact mem_image.mpr ⟨_,h,turn_inv U i⟩
  rw [e]
  rcases i with ((x|y)|x)
  · by_cases h : x ∈ U <;> simp [pick,turn,h]
  · simp [pick,turn]
  · by_cases h : x ∈ U <;> simp [pick,turn,h]

theorem remove (a : Alt A) (Y U : Finset E) (R : Finset X) (sub : U ⊆ Y) :
    Reg (pend A) (pick Y R U) ↔ Reg A ((Y \ U).disjSum R) := by
  induction U using Finset.induction_on generalizing Y with
  | empty =>
    rw [sdiff_empty, show pick Y R ∅ = (Y.disjSum R).image (inl (β := E)) by
      ext i; cases i <;> simp [pick]]
    exact reg_image inl_injective fun _ _ _ _ => rfl
  | @insert e U he ih =>
    have hy := sub (mem_insert_self ..)
    let S := pick Y R (insert e U)
    have h1 : inr e ∈ S := by simp [S,pick]
    have h2 : inl (inl e) ∈ S := by simp [S,pick,hy]
    have ed : Edge (pend A) (inr e) (inl (inl e)) := by simp [Edge,pend]
    have lim : ∀ j ∈ S, Edge (pend A) (inr e) j → j = inl (inl e) := by
      rintro (j|j) _ hj
      · by_cases g : j = inl e
        · rw [g]
        · simp [Edge,pend,g] at hj
      · simp [Edge,pend] at hj
    have del : S \ {inr e,inl (inl e)} = pick (Y.erase e) R U := by
      ext i
      rcases i with ((i|i)|i) <;> simp [S,pick] <;> grind
    rw [reg_leaf (pend_alt a) h1 h2 ed lim, del,
      ih (Y.erase e) (by grind),show Y.erase e \ U = Y \ insert e U by ext; grind]

theorem reg (a : Alt A) (Y : Finset E) (R : Finset X) (U : Finset E) :
    Reg (mat A U) (pick Y R U) ↔ Reg A ((Y ∆ U).disjSum R) := by
  rw [← reg_image (A := mat A U) (B := pend A) (turn_inv U).injective (fun _ _ _ _ => rfl),
    image_turn, remove a _ _ _ (by grind),
    show (U ∪ Y) \ (U ∩ Y) = Y ∆ U by ext; grind]

end Side
end LDMI
