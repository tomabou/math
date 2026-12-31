import Rank2.Online.Build
import Rank2.Online.Program

/-! Building complete tables with no tail of deferred updates. -/
set_option autoImplicit false
namespace Rank2.Online
open Address
variable {I A : Type} [Address I]

theorem buildTree_same {f g : I → Run A} (hf : ∀ i, Same (f i) (g i))
    (d : ℕ) (l : List I) : Same (buildTree f d l) (buildTree g d l) := by
  induction d generalizing l with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    match l with
    | [] => exact ⟨rfl,rfl⟩
    | [i] => simp only [Same,buildTree,(hf i).1,(hf i).2,and_self]
    | i::j::xs => simp only [Same,buildTree,(ih _).1,(ih _).2,and_self]

namespace Store

omit [Address I] in
theorem equal {t u : Store I A} (he : t.index=u.index) (ht : t.tree=u.tree) : t=u := by
  cases t
  cases u
  cases he
  cases ht
  rfl

variable (l : List I) (hs : Sorted l) (hall : ∀ i, i ∈ l) (f : I → Run A)

def build (l : List I) (hs : Sorted l) (hall : ∀ i, i ∈ l) (f : I → Run A) :
    Run (Store I A) :=
  let t := buildTree f (l.length+1) l
  have full : ∀ i, (t.val.read (key i)).val.isSome := by
    intro i
    have h := (buildTree_ok f (l.length+1) _ l (Nat.lt_succ_self _) (covers _) hs).read i (hall i)
    exact Option.isSome_iff_exists.mpr ⟨_,h⟩
  ⟨⟨key,inj,t.val,full⟩,t.work+16*l.length+16,t.peak⟩

theorem read_build (i : I) : ((build l hs hall f).val.read i).val = (f i).val := by
  apply Option.some.inj
  rw [← read_eq]
  exact (buildTree_ok f (l.length+1) _ l (Nat.lt_succ_self _) (covers _) hs).read i (hall i)

theorem depth_build : (build l hs hall f).val.tree.depth ≤ limit l.length :=
  (buildTree_ok f (l.length+1) _ l (Nat.lt_succ_self _) (covers _) hs).depth

theorem peak_build : (build l hs hall f).peak = leafPeak f l :=
  (buildTree_ok f (l.length+1) _ l (Nat.lt_succ_self _) (covers _) hs).peak

theorem work_build : (build l hs hall f).work ≤
    leafWork f l + 256 * limit l.length * l.length + 24 := by
  have ht := (buildTree_ok f (l.length+1) _ l (Nat.lt_succ_self _) (covers _) hs).work
  have hu := allot_outer l.length
  dsimp only [build]
  omega

theorem same_build {f g : I → Run A} (hf : ∀ i, Same (f i) (g i)) :
    Same (build l hs hall f) (build l hs hall g) :=
  ⟨equal rfl (buildTree_same hf _ _).1,
    congrArg (fun n => n+16*l.length+16) (buildTree_same hf _ _).2⟩

end Store
end Rank2.Online
