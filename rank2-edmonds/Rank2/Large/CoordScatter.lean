import Rank2.Large.Order
import Rank2.Large.CoordBook

/-! Write compact values back to the original addresses. Only the
successive indexed writes are needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.CompactIndex
open Run Code Flow Finset
variable {E I K : Type} [Field K] [DecidableEq K] [Fintype E] [Online.Address E] [DecidableEq E] [Fintype I] [Online.Address I]
  {m n : ℕ} {f : I → E} {x : E → K} {y : I → K}

abbrev Vectors (E I : Type) := Both (Table E Scalar) (Table I Scalar)

def scatter (f : I → E) : List I → Code (Vectors E I) (Table E Scalar)
  | [] => .fst
  | i::l => .write (scatter f l) (.addr (f i)) (.atIdx .snd i)

def patch (f : I → E) (x : E → K) (y : I → K) : List I → (E → K)
  | [] => x
  | i::l => Function.update (patch f x y l) (f i) (y i)

omit [Online.Address E] [Online.Address I] in
theorem scatter_ok (f : I → E) (x : E → K) (y : I → K) (l : List I) (h : K → ℕ) :
    Meets ((scatter f l).run h (x,y)) (patch f x y l) (l.length*4) 0 := by
  induction l with
  | nil => exact ⟨rfl,le_rfl,le_rfl⟩
  | cons i l ih =>
    rw [scatter,patch,List.length_cons,Nat.succ_mul]
    exact ⟨by simp only [Code.run,Run.bind_val,Run.step,Code.atIdx,Run.pure,ih.1],
      Nat.add_le_add_right ih.2.1 _,max_le ih.2.2 (Nat.zero_le _)⟩

omit [Fintype E] [Fintype I] [Field K] [DecidableEq K] [Online.Address E] [Online.Address I] in
theorem patch_on (hf : Function.Injective f) (x : E → K) (y : I → K) (l : List I)
    {i : I} (hi : i ∈ l) : patch f x y l (f i) = y i := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    by_cases he : i = j
    · subst j; simp [patch]
    · rw [patch,Function.update_of_ne (show f i ≠ f j from fun h => he (hf h))]
      exact ih ((List.mem_cons.mp hi).resolve_left he)

omit [Fintype E] [Fintype I] [Field K] [DecidableEq K] [Online.Address E] [Online.Address I] in
theorem patch_off (x : E → K) (y : I → K) (l : List I)
    {i : E} (hi : ∀ j, i ≠ f j) : patch f x y l i = x i := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [patch,Function.update_of_ne (hi j),ih]

def writeBack (f : I → E) : Code (Vectors E I) (Table E Scalar) := scatter f (Online.ordered univ)

omit [Online.Address E] in
theorem writeBack_ok (hf : Function.Injective f) (x : E → K) (y : I → K) (h : K → ℕ)
    {z : E → K} (hin : ∀ i, z (f i) = y i) (hout : ∀ i, (∀ j, i ≠ f j) → z i = x i) :
    Meets ((writeBack f).run h (x,y)) z (Fintype.card I*4) 0 := by
  have he : patch f x y (Online.ordered univ) = z := by
    funext i
    by_cases hh : ∃ j, i = f j
    · obtain ⟨j,rfl⟩ := hh
      rw [patch_on hf _ _ _ (by simp),hin]
    · rw [patch_off _ _ _ (not_exists.mp hh),hout _ (not_exists.mp hh)]
  have ht := scatter_ok f x y (Online.ordered univ) h
  rw [Online.length_ordered,card_univ,he] at ht
  exact ht

end Rank2.Large.CompactIndex
