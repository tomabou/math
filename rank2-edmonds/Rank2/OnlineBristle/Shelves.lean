import Rank2.OnlineBristle.Retrieval

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Forest.Space UniformForest UniformForest.Queue Internal Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t : ℕ} {Y : Memory m p} {q : Meso.Delay.Handler m n p a}
    {R : Vector (Thin.Choice (Line m)) m} {r : Bristle.Index Y}
open scoped Classical

variable {S : Finset Y.nodes} {y : Code A (Forecast.Rows m)}

@[macro_inline] def shelvesEC (v : Layout Y) (R : Vector (Thin.Choice (Line m)) m)
    {u : Code A (OnlineShelf.Cells Y (indices Y R) S)} (hu : EC u c 1)
    (s : Shape m) (hy : EC y c b) (hc : 2*limit m+8 ≤ c) (hb : b+2 ≤ c) :
    Queue.Panels Y S (OnlineShelf.shelves (indices Y R) S u y) c 2 :=
  fun j hj => {
    slots := ⟨(viewAt R j).1,fun i => ⟨i.val,by rw [← countAt];exact i.isLt⟩⟩
    order := by
      refine ⟨fun _ _ h => h,?_⟩
      intro l
      change Fin (indices Y R j.idx).1 at l
      exact ⟨Fin.cast (countAt R j).symm l,Fin.ext rfl⟩
    value := entry R j
    correct := entry_eq R j
    read := fun i l => by
      dsimp only [OnlineShelf.shelves]
      rw [dite_eq_left hj,← entry_eq R j l]
      exact projectEC v.physical v.valid (readEC v R hu s j hj l hc) hy
        (by omega) i (entry R j l)
  }

variable {view : J → I} {M : Code A B} {f : Select (Both A B) I}

@[macro_inline] def appendFF (e : EC M c b) (h : FF' f view c t) :
    FF' (OnlineShelf.append M f) view c (1+b+1+(t+(1+1)+1)+1) :=
  FF'.keep e (h.bind fun j => FF'.send (view:=view) j EC.fst)

end Rank2.OnlineBristle

