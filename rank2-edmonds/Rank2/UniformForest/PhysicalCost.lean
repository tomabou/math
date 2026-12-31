import Rank2.Online.Composite
import Rank2.Stack

/-! Range construction for the finite index dictionaries used by
the physical forest kernels. Account for the two coordinates together:
a product with a fixed two-element type needs a single linear scan. -/
set_option autoImplicit false
namespace Rank2.UniformForest.PhysicalCost
open Online
variable {I : Type} {n m p : ℕ}

def indices (I : Type) [Address I] [Listing I] : Run (Fintype I) :=
  let r := Listing.make (I:=I) ()
  ⟨⟨⟨r.val,Listing.sorted.nodup⟩,fun i => Listing.all i⟩,r.work+4,r.peak⟩

theorem supplied [Address I] [Listing I] [f : Fintype I] :
    (indices I).val = f :=
  Subsingleton.elim ..

theorem range_cost (n : ℕ) :
    (indices (Fin n)).work ≤ 16*n+12 := by
  exact Nat.add_le_add_right (Listing.finUp_ok n n le_rfl).2.2.2.1 4

theorem quiet [Address I] [Listing I] : (indices I).peak = 0 :=
  Listing.peak

abbrev cost (n : ℕ) := 72*n+84

theorem line_cost (n : ℕ) :
    (indices (Line n)).work ≤ cost n := by
  change (Listing.prodRows (Fin n) (Fin 2) ()).work + 4 ≤ 72*n+84
  have hx : (Listing.make (I:=Fin n) ()).work ≤ 16*n+8 :=
    (Listing.finUp_ok n n le_rfl).2.2.2.1
  have hy : (Listing.make (I:=Fin 2) ()).work ≤ 16*2+8 :=
    (Listing.finUp_ok 2 2 le_rfl).2.2.2.1
  unfold Listing.prodRows
  split
  · simp only [Run.step]; omega
  simp only [(rows_ok _ _).2.1,Listing.length,Fintype.card_fin]
  omega

/-- A subtype dictionary can be read directly from the contributing
list of addresses. Count a visit even for a proof-only retagging. -/
def tag (P : I → Prop) : (l : List I) → (∀ i ∈ l, P i) → Run (List (Subtype P))
  | [], _ => .step [] 8
  | i::l, h =>
    let t := tag P l (fun j hj => h j (.tail i hj))
    ⟨⟨i,h i (.head _)⟩::t.val,16+t.work,t.peak⟩

theorem tag_ok (P : I → Prop) (l : List I) (h : ∀ i ∈ l, P i) :
    let r := tag P l h
    r.val = l.attachWith P h ∧ r.work = 16*l.length+8 ∧ r.peak = 0 := by
  induction l with
  | nil => simp [tag,Run.step]
  | cons i l ih =>
    simp only [tag,List.attachWith_cons,List.length_cons,(ih _).1,(ih _).2.1,(ih _).2.2]
    exact ⟨trivial,by omega,trivial⟩

/-- The cost of attaching one cache mask. -/
abbrev attachCost (s : Finset I) := 16*s.card+8

theorem tagged (s : Finset I) (l : List I) (hl : s.val = (l : Multiset I)) :
    let r := tag (fun i => i ∈ s) l (fun i hi => by
      change i ∈ s.val
      rw [hl]
      exact hi)
    r.val.map Subtype.val = l ∧ r.work = attachCost s ∧ r.peak = 0 := by
  have hn : s.card = l.length := by
    change s.val.card = _
    rw [hl];rfl
  simp only [(tag_ok _ _ _).1,(tag_ok _ _ _).2.1,(tag_ok _ _ _).2.2,attachCost,hn]
  simp

theorem subset [Fintype I] (s : Finset I) :
    attachCost s ≤ 16*Fintype.card I+8 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.card_le_univ _)) _

end Rank2.UniformForest.PhysicalCost

