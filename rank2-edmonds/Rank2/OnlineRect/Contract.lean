import Rank2.OnlineRect.Joined

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRect
open Online Online.Ordinal
open MM Code Numbered
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] [Fintype T] [Numbered T]

def across (x : Code A (Mat I T)) (k d : ℕ) : Code A (Mat I (Fin k × Fin d)) :=
  matrix fun i j =>
    if h : (finProdFinEquiv j).val < size T then
      Code.get x i (code.symm ⟨(finProdFinEquiv j).val,h⟩)
    else .lit false

def down (x : Code A (Mat T J)) (k d : ℕ) : Code A (Mat (Fin k × Fin d) J) :=
  matrix fun i j =>
    if h : (finProdFinEquiv i).val < size T then
      Code.get x (code.symm ⟨(finProdFinEquiv i).val,h⟩) j
    else .lit false

theorem across_eq (x : Code A (Mat I T)) (h : size T ≤ k*d) :
    across x k d = padCode (Function.Embedding.refl I) (strip h) x := by
  unfold across padCode Code.matrix
  congr 1
  funext i
  congr 1
  funext j
  dsimp only
  by_cases hi : j ∈ Set.range (strip h)
  · obtain ⟨a,rfl⟩ := hi
    simp only [slot_up,slot_refl,strip_val,dite_eq_left (code a).isLt,Fin.eta,Equiv.symm_apply_apply]
  · rw [slot_refl,slot_out _ _ _ hi,dite_eq_right]
    intro hj
    exact hi ⟨code.symm ⟨(finProdFinEquiv j).val,hj⟩,
      section_some h (by simp only [sectionAt,dite_eq_left hj])⟩

theorem down_eq (x : Code A (Mat T J)) (h : size T ≤ k*d) :
    down x k d = padCode (strip h) (Function.Embedding.refl J) x := by
  unfold down padCode Code.matrix
  congr 1
  funext i
  congr 1
  funext j
  dsimp only
  by_cases hi : i ∈ Set.range (strip h)
  · obtain ⟨a,rfl⟩ := hi
    simp only [slot_up,slot_refl,strip_val,dite_eq_left (code a).isLt,Fin.eta,Equiv.symm_apply_apply]
  · rw [slot_out _ _ _ hi,dite_eq_right]
    intro hj
    exact hi ⟨code.symm ⟨(finProdFinEquiv i).val,hj⟩,
      section_some h (by simp only [sectionAt,dite_eq_left hj])⟩

noncomputable def contract (p : Product I J (Fin d)) (k : ℕ) : Product I J T :=
  (.pair (across .fst k d) (down .snd k d) : Code (Args I J T) _).seq (joined p k)
    |>.seq (Code.getRows id id)

theorem contract_eq (p : Product I J (Fin d)) (h : size T ≤ k*d) :
    contract (T:=T) p k = padProduct (Function.Embedding.refl I) (Function.Embedding.refl J)
      (strip h) (joined p k) := by
  rw [contract,padProduct,across_eq _ h,down_eq _ h]
  rfl

variable [Address I] [Address J] [Address T] [Listing I] [Listing J] [Listing T]

@[macro_inline] def contractEC {p : Product I J (Fin d)} (e : EC p c 0) (k : ℕ)
    (hc : 128+2*Listing.fee I+Listing.fee J+Listing.fee T ≤ c) :
    EC (contract (T:=T) p k) c (64+3*Listing.fee I+Listing.fee J) := by
  emit_ec [@joinedEC,e]

end Rank2.OnlineRect

