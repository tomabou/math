import Rank2.Meso.Initialize
import Rank2.OnlineLocal.Sum

/-! Read individual entries using the stored factors. Every term in the inner sum is charged. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
variable {I J T K : Type} [Field K] [DecidableEq K] {A : Wire}
    {x : A K} {g : Gauge K} {w v h b : ℕ}
    {M : Matrix I J K} {D : Matrix J T K} {a : Bank A I J} {d : Bank A J T}

def Bank.fixed [Fintype J] [Online.Address J] (a : Bank A I J) (d : Bank A J T) : Bank A I T :=
  fun i k => Code.fixedSum fun j => .mul (a i j) (d j k)

theorem Delivers.fixed [Fintype J] [Online.Address J] (ha : Delivers g a x M w h)
    (hd : Delivers g d x D v b) :
    Delivers g (Bank.fixed a d) x (M * D)
      (Fintype.card J*(w+(v+1)+1)+1) (Fintype.card J*(h+b+2+3)+2) := by
  intro i k
  rw [Matrix.mul_apply]
  exact Gives.fixedSum fun j => (ha i j).mul (hd j k)

end Rank2.Forest

namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

def left (m n p a : ℕ) : Bank (Held m n p a) (Fin n) (Line m) :=
  Bank.add (Code.get (.seq .fst .fst)) (Bank.fixed
    (Code.get (.seq .snd .fst)) (Code.get (.seq (.seq (.seq .snd .snd) .snd) .fst)))

def core (m n p a : ℕ) : Bank (Held m n p a) (Line m) (Line m) :=
  Bank.add (Code.get (.seq (.seq .fst .snd) .fst)) (Bank.fixed
    (Code.get (.seq (.seq .snd .snd) .fst)) (Code.get (.seq (.seq (.seq .snd .snd) .snd) .fst)))

def right (m n p a : ℕ) : Bank (Held m n p a) (Line m) (Fin p) :=
  Bank.add (Code.get (.seq (.seq .fst .snd) .snd)) (Bank.fixed
    (Code.get (.seq (.seq .snd .snd) .fst)) (Code.get (.seq (.seq (.seq .snd .snd) .snd) .snd)))

def entryH (a h : ℕ) := h + (2*a*(h+h+2+3)+2) + 3

theorem read {I J : Type} [Fintype I] [Fintype J] {M : Matrix I J K}
    {r : Code (Held m n p a) (Mat I J)} (hr : Cost g r A M 0 h) :
    Delivers g (Code.get r) A M 4 h :=
  Delivers.read hr.run hr.low

theorem left_ok (ha : Base g h A L C R) :
    Delivers g (left m n p a) A L (20*width a) (entryH a h) := by
  have hu := Cost.fst ha.dense.low A.2
  have hv := Cost.snd A.1 ha.factors
  rw [ha.left]
  exact ((read hu.left).add ((read hv.left).fixed (read hv.right.right.left))).weaken
    (by rw [line_size]; unfold width;omega) (by rw [line_size];unfold entryH;ring_nf;omega)

theorem core_ok (ha : Base g h A L C R) :
    Delivers g (core m n p a) A C (20*width a) (entryH a h) := by
  have hu := Cost.fst ha.dense.low A.2
  have hv := Cost.snd A.1 ha.factors
  rw [ha.core]
  exact ((read hu.right.left).add ((read hv.right.left).fixed (read hv.right.right.left))).weaken
    (by rw [line_size]; unfold width;omega) (by rw [line_size];unfold entryH;ring_nf;omega)

theorem right_ok (ha : Base g h A L C R) :
    Delivers g (right m n p a) A R (20*width a) (entryH a h) := by
  have hu := Cost.fst ha.dense.low A.2
  have hv := Cost.snd A.1 ha.factors
  rw [ha.right]
  exact ((read hu.right.right).add ((read hv.right.left).fixed (read hv.right.right.right))).weaken
    (by rw [line_size]; unfold width;omega) (by rw [line_size];unfold entryH;ring_nf;omega)

end Delay
end Rank2.Meso
