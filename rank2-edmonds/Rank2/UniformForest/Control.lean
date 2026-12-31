import Rank2.UniformForest.Prepare
import Rank2.UniformForest.Setup

/-! Preprocessing and running a chart, with all preparation charged
against a lower bound that holds for any execution of the old route. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Forest.Bfs
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {d : Sheet m} {r : P.Nodes} {v : Fin m}

open Circuit
variable {B D W : Support m}

namespace Scan

open Online
variable {I : Type} {F : Atlas m I} {L : Plan F} {A : Wire}

theorem route_min (hp : L.Legal) :
    MinWork (Device.route (A:=A) hp) m := by
  intro K _ _ h a w b r hr
  let f : Frames m :=
    ⟨Vector.ofFn (inspect (sheet hp)),
      Vector.ofFn (gather (sheet hp) (inspect (sheet hp)))⟩
  have hf : Read (sheet hp) f := by
    constructor <;> intro v <;> simp [f,Vector.get] <;> rfl
  obtain ⟨n,hl,ht⟩ := observed h a hf
  rw [hr.work ht]
  exact (lower _ _).trans hl

variable {e : Notes m p} {j : Bits m} {S : Y.Stamps} {c : Y.nodes → Bool}

@[macro_inline] def control (A : Wire) (d : Sheet m) (e : Notes m p) (j : Bits m)
    (hu : Describes d Y) (hs : Coded S e) (hj : Named Y c j)
    (he : Inside Y.forest.active D) :
    FF' (Device.route (A:=A) (S.legal he c)) (unpacked (S.legal he c)) 2049 257 :=
  let h := prepare_ok hu hs hj he
  FF'.setup (prepare d e j)
    (by have hw := h.work;unfold fillW at hw;omega)
    (Nat.eq_zero_of_le_zero h.peak)
    (route_min _)
    (fun x hx => route A x (by rw [hx];exact h.val))

end Scan
end Rank2.UniformForest
