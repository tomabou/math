import Rank2.Internal.SeatApply

/-! A history extension takes three independently stored lists.
Processing them in sequence avoids any uncosted union or deduplication
of the incoming sets. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Layout.Seat
open Internal Large Large.Flow
variable {m q n k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {s : Layout m q} {i : Fin m} {j : Fin q} {S : Area m} {g : Gauge K}
  {W : Wire} {x : W K}

variable {A B C : Area m}

def fillThree (s : Layout m q) (A B C : Area m) :=
  fill (fill (fill s A) B) C

theorem fillThree_ok (h : (s.area ∪ (A ∪ (B ∪ C))).card ≤ q) :
    s.Extends (fillThree s A B C) ∧
      (fillThree s A B C).area = s.area ∪ (A ∪ (B ∪ C)) := by
  rw [←Finset.union_assoc,←Finset.union_assoc] at h ⊢
  have h₂ : ((s.area ∪ A) ∪ B).card ≤ q :=
    (Finset.card_le_card Finset.subset_union_left).trans h
  have h₁ : (s.area ∪ A).card ≤ q :=
    (Finset.card_le_card Finset.subset_union_left).trans h₂
  have hx := fill_ok h₁
  rw [←hx.2] at h₂ h ⊢
  have hy := fill_ok h₂
  rw [←hy.2] at h ⊢
  have hz := fill_ok h
  exact ⟨Extends.trans (t:=fill s A) hx.1
    (Extends.trans (t:=fill (fill s A) B) hy.1 hz.1),hz.2⟩

def placeThree (s : Layout m q) (A B C : Area m) : Flow W W (Layout m q) :=
  ((enqueue s A).bind fun x =>
    (enqueue x B).bind fun y => enqueue y C).runOn (begin s)

def three (q n : ℕ) := 3*q + 3*time q n

theorem placeThree_ok (g : Gauge K) (x : W K) (s : Layout m q)
    (ha : A.card ≤ n) (hb : B.card ≤ n) (hc : C.card ≤ n) :
    Holds (placeThree s A B C) (height g) x x (fillThree s A B C) (three q n) 0 := by
  have h₁ := enqueue_ok g s ha
  have h₂ := enqueue_ok g (fill s A) hb
  have h₃ := enqueue_ok g (fill (fill s A) B) hc
  exact ((h₁.bind (h₂.bind h₃)).runOn (begin_ok g x s).run).weaken
    (by unfold three;omega) le_rfl

end Rank2.Local.Layout.Seat
