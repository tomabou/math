import Rank2.UniformForest.InteriorTrail

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue

namespace Trail

variable {i : Fin m}

@[macro_inline] def index (hr : r.Fits B) (i : Fin m) (hi : B i = true) :
    Fin (count B) :=
  ⟨(r.number i).getD 0,by rw [hr.number hi];exact Fin.isLt _⟩

theorem index_eq (hr : r.Fits B) (hi : B i = true) :
    index hr i hi = Component.locate (Component.points_cover B) i hi := by
  apply Fin.ext
  simp [index,hr.number hi]

@[macro_inline] def slot (hr : r.Fits B) (i : Fin (count B)) :=
  r.point (Fin.cast hr.card.symm i)

theorem slot_eq (hr : r.Fits B) (i : Fin (count B)) :
    slot hr i = Component.points B i := by
  exact (hr.atIndex (Fin.cast hr.card.symm i)).trans (by simp)

@[macro_inline] def pin (hr : r.Fits B) (f : Fin m → Bool) (hf : f=B)
    (z : Inner.Defect (count B)) (i : Fin m) :=
  if hi : f i then z.pin (index hr i (hf ▸ hi)) else 0

theorem pin_eq (hr : r.Fits B) (f : Fin m → Bool) (hf : f=B)
    (z : Inner.Defect (count B)) :
    pin hr f hf z = z.pins (Component.points_cover B) := by
  subst f
  funext i
  simp [pin,Inner.Defect.pins,index_eq]

variable {X : Code A (Point m)} {S : Code A (Point (count B))}

@[macro_inline] def endpoint (hr : r.Fits B) (f : Fin m → Bool) (hf : f=B)
    (x : EC X c a) (y : EC S c b) (hc : a+b+32 ≤ c) :
    EC (Inner.endpoint (Component.points_cover B) X S) c 32 := by
  apply EC.pad
  refine EC.tab (a:=0) ?_ (by simp only [Auto.feeFin];omega)
  · intro i
    by_cases hi : f i = true
    · have h : B i = true := hf ▸ hi
      rw [dite_eq_left h,←index_eq hr h]
      exact (x.atIdx i (by omega)).add (y.atIdx (index hr i h) (by omega)) (by omega)
    have h : ¬ B i = true := hf ▸ hi
    rw [dite_eq_right h]
    exact x.atIdx i (by omega)
  · simp [Auto.feeFin]

end Trail
end Rank2.UniformForest.Interior
