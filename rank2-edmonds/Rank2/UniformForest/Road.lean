import Rank2.UniformForest.Enumerate

/-! Ordered occurrence lists with a constant-time partial inverse. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {B : Support m}

structure Road (m : ℕ) where
  labels : ℕ
  table : Slots.Book m labels
  bucket : Fin labels
  valid : table.Valid

namespace Road

def size (r : Road m) := r.table.count r.bucket
def point (r : Road m) := r.valid.point r.bucket
def number (r : Road m) (i : Fin m) := (r.table.find r.bucket i).val

def Fits (r : Road m) (B : Support m) :=
  ∀ i, r.table.owners.get i = some r.bucket ↔ B i = true

variable {r : Road m} {i : Fin m}

theorem Fits.card (h : r.Fits B) : r.size = count B := r.valid.cardinal r.bucket h

theorem Fits.atIndex (h : r.Fits B) (j : Fin r.size) :
    r.point j = Component.points B (Fin.cast h.card j) := by
  let s := Finset.univ.filter fun i => B i
  have hc : s.card = r.size := h.card.symm
  have hg : ∀ j, r.point j ∈ s := by
    intro j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h _).mp (r.valid.belongs r.bucket j).1⟩
  have he := Finset.orderEmbOfFin_unique hc hg (r.valid.increasing r.bucket)
  rw [he,Finset.orderEmbOfFin_apply]
  unfold Component.points
  exact (Finset.orderEmbOfFin_apply s rfl (Fin.cast h.card j)).symm

theorem Fits.number (h : r.Fits B) (hi : B i = true) :
    r.number i = some (Component.locate (Component.points_cover B) i hi).val := by
  let j := Component.locate (Component.points_cover B) i hi
  let k := Fin.cast h.card.symm j
  have he : r.point k = i := by
    rw [h.atIndex]
    simp [k,j]
  exact (congrArg r.number he.symm).trans (r.valid.belongs r.bucket k).2

def seek (r : Road m) (i : Fin m) : Option (Fin r.size) :=
  (r.number i).bind fun t => if h : t < r.size then some ⟨t,h⟩ else none

theorem Fits.seek (h : r.Fits B) (hi : B i = true) :
    r.seek i = some (Fin.cast h.card.symm
      (Component.locate (Component.points_cover B) i hi)) := by
  unfold Road.seek
  rw [h.number hi]
  simp [h.card]
  rfl

end Road
end Rank2.UniformForest
