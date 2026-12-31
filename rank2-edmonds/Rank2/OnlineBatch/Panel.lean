import Rank2.Large.RightBlock
import Rank2.Online.PrepareMore
import Rank2.OnlineBatch.Narrow

/-! A sparse panel consists of dynamically generated lists of rows
and programs for fetching the corresponding entries. Body generation
is delayed until that row is reached. -/
set_option autoImplicit false
namespace Rank2.Online
open Large Listing
variable {I E U : Type} {A B : Wire} {a b c d k : ℕ}

theorem AtLeast.sumList (p : E → Code A Scalar) (l : List E) :
    AtLeast (Code.sumList p l) l.length := by
  induction l with
  | nil => exact AtLeast.none _
  | cons i l ih =>
    intro K _ _ h x
    have ht := ih h x
    simp only [Code.sumList,Code.add,Code.run,Run.bind_work,Run.step,Arith.cost,List.length_cons]
    omega

theorem AtLeast.fixedSum [Fintype E] [Address E] (p : E → Code A Scalar) :
    AtLeast (Code.fixedSum p) (Fintype.card E) := by
  rw [Code.fixedSum,← Finset.card_univ,← length_ordered]
  exact AtLeast.sumList _ _

namespace Batch

structure Panel (D : Deck A E U) (c a k b : ℕ) where
  load : U → Run (Finset E)
  value : ∀ u, (load u).val = D.slots u
  work : ∀ u, (load u).work ≤ listCost k (D.slots u).card+b*16384
  peak : ∀ u, (load u).peak=0
  entry : ∀ u, ∀ i ∈ D.slots u, EC (D.probe i u) c a

namespace Panel
variable {D : Deck A E U}

@[macro_inline] def via {p : Code B A} (t : Panel D c a k b) (e : EC p c d) :
    Panel (D.via p) c (d+a+1) k b :=
  ⟨t.load,t.value,t.work,t.peak, fun u i h => e.seq (t.entry u i h)⟩

variable [Fintype E] [Fintype I] [Address E] {p : Code A (Mat I E)}

@[macro_inline] def term (t : Panel D c a k b) (e : EC p c d) (i : I) (u : U)
    (hc : a+d+8 ≤ c := by decide) :
    EC (Code.fixedSum fun j : D.slots u => Code.mul (Code.get p i j.val)
      (D.probe j.val u)) (c+k) (0+k+b+1) := by
  refine EC.prepareMore (c:=c) (a:=0) (fun _ => t.load u)
    (t.value u) (t.work u) (t.peak u) ?_ ?_
  · intro S hS
    rw [← hS]
    refine EC.fixedSum (a:=0) ?_ (by change 0+(1+1)+1 ≤ c;omega)
    intro j
    have hj := t.entry u j.val (hS ▸ j.property)
    exact EC.mul ((e.atIdx i (by omega)).atIdx j.val (by omega)) hj (by omega)
  · rw [← Fintype.card_coe]
    exact AtLeast.fixedSum _

@[macro_inline] def applyTo [Fintype U] [Address U] [Listing U]
    (t : Panel D c a k b) (e : EC p c d) (Y : Finset I)
    [Address I] (hc : a+b+d+fee U+8 ≤ c := by decide) :
    EC (D.applyTo Y p) (c+k) 2 :=
  EC.tab (fun i => EC.tab (fun u => t.term e i.val u (by omega)) (by omega))
    (by change _+1+1 ≤ c+k;omega)

end Panel
end Batch
end Rank2.Online
