import Rank2.OnlinePack.Station
import Rank2.Forest.Slide
import Rank2.UniformForest.Display

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Code OnlineAssets
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


open UniformForest
open UniformDense (Post fill fill_ok)
variable {U V : Support m} {x y : UniformForest.Road m}

def describe (B : Support m) : Run (UniformForest.Road m) :=
  let v := fill fun i => .step (if B i then some (0 : Fin 1) else none) 16
  let r := Slots.build v.val
  ⟨⟨1,r.val,0,(Slots.build_ok v.val).val.2⟩,v.work+r.work+16,max v.peak r.peak⟩

theorem described (B : Support m) : Post (describe B) (128*m+256) 0 (fun r => r.Fits B) := by
  let f := fun i => Run.step (if B i then some (0 : Fin 1) else none) 16
  have hf := fill_ok (f:=f) (w:=16) (b:=0)
    (P:=fun i v => v = some (0 : Fin 1) ↔ B i = true)
    (fun i => ⟨by simp [f,Run.step],le_rfl,le_rfl⟩)
  have hg := Slots.build_ok (fill f).val
  refine ⟨?_,?_,max_le hf.peak hg.peak⟩
  · intro i
    change (Slots.build (fill f).val).val.owners.get i = some (0 : Fin 1) ↔ _
    rw [hg.val.1]
    exact hf.val _
  · exact (Nat.add_le_add_right (Nat.add_le_add hf.work hg.work) 16).trans
      (by unfold UniformDense.fillW Slots.buildW;omega)

namespace Path

@[macro_inline] def point (h : x.Fits U) : Fin (count U) → Fin m :=
  Eq.mp (congrArg (fun n => Fin n → Fin m) h.card) x.point

theorem point_eq (h : x.Fits U) (i : Fin (count U)) :
    point h i = Component.points U i := by
  have he {r n : ℕ} (f : Fin r → Fin m) (hh : r=n) (j : Fin n) :
      Eq.mp (congrArg (fun k => Fin k → Fin m) hh) f j = f (j.cast hh.symm) := by
    subst n
    rfl
  exact (he x.point h.card i).trans ((h.atIndex (i.cast h.card.symm)).trans (by simp))

@[macro_inline] def inject (h : x.Fits U) : Fin (count U) ↪ Fin m :=
  ⟨point h, fun i j e => (Component.points U).injective (by rwa [←point_eq h,←point_eq h])⟩

theorem inject_eq (h : x.Fits U) : inject h = Component.points U :=
  Function.Embedding.ext (point_eq h)

@[macro_inline] def sub (a : x.Fits U) (b : y.Fits V) (h : Inside U V)
    (i : Fin (count U)) : Fin (count V) :=
  let c : y.number (point a i) = some (subIndex h i).val := by
    rw [point_eq a]
    exact b.number (h _ (Component.mem (Component.points_cover U) i))
  ⟨(y.number (point a i)).getD 0,by rw [c]; exact (subIndex h i).isLt⟩

theorem sub_eq (a : x.Fits U) (b : y.Fits V) (h : Inside U V) :
    sub a b h = subIndex h := by
  funext i
  apply Fin.ext
  change (y.number (point a i)).getD 0 = (subIndex h i).val
  rw [point_eq a,b.number (h _ (Component.mem (Component.points_cover U) i))]
  rfl
end Path

end Rank2.OnlinePack

