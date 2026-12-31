import Rank2.UniformForest.Doubling
import Rank2.Forest.EntranceStart

/-! The two preparatory services using only physical parent headers. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Navigation
open Forest Products PathCode

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {q : Circuit.Reader A (Key m (Channel p) Unit)}

def parents (d : Sheet m) (i : Fin m) := (d.read i).parent

@[macro_inline] def ancestors (A : Wire) (c : ℕ) (hd : Describes D Y) :
    Marks (Forest.Road.compile (A:=A) Y.cover.parent) Lifts.read c (charge m) where
  run _ _ := lift (parents D)
  ok := by
    intro K _ _ N h x y hx
    have hl := lift_ok (parents D)
    have he : parents D = Y.cover.parent := funext hd.parent
    obtain ⟨w,hw⟩ := compiled h x Y.cover.parent
    refine ⟨w,?_,?_⟩
    · rw [hl.val,Nat.eq_zero_of_le_zero hl.peak,he]
      exact hw
    · have := rate_large (N+w)
      exact (hl.work.trans (Nat.le_add_left _ (c*w))).trans
        (Nat.le_mul_of_pos_right _ (by omega))
  same _ _ _ := ⟨rfl,rfl⟩

@[macro_inline] def forecast (hd : Describes D Y) (r : Reader q c b)
    (hc : 2*b+128 ≤ c) :
    EC (Forecast.compute Y q) c (2*OnlineLocal.price m+20) :=
  (OnlineLocal.Predict.create (parents D)
    (f:=fun i j => q (.core i j)) (r:=fun i _ => q (.terminal i Board.live))
    (fun _ _ => r.slot _) (fun _ _ => r.slot _) hc).relabel (by
      unfold Forecast.compute
      rw [show parents D = Y.cover.parent from funext hd.parent])

end Navigation
end Rank2.UniformForest
