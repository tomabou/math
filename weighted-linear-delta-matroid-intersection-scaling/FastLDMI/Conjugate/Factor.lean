import FastLDMI.Conjugate.Sets
import FastLDMI.Fold.Completion

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Conjugate
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}
open Peel Crossing
variable {J : Finset (Fin k)} {a b : Fin k} {U : Finset V} {v : Axis V}

def main (v : Axis V) (D : Finset V) (s : Fin k → Event V K) :=
  Shear.transport false (omitFlag D 0 v.len) (List.ofFn s)

def rest (v : Axis V) (D : Finset V) (s : Fin k → Event V K) :=
  Peel.prod s (univ \ active s D 0 v.len)

theorem main_val (v : Axis V) (D : Finset V) (s : Fin k → Event V K) :
    main v D s = Peel.prod s (active s D 0 v.len) := by classical exact (active_action _ _ _ _ false).symm

theorem main_unit (r : Path P U s) (v : Axis V) (D : Finset V) :
    IsUnit (main v D s).det := by rw [main_val];exact prod_unit r _

theorem factor (r : Path P U s) (v : Axis V) (D : Finset V) :
    r.L k = main v D s * (rest v D s * r.L 0) := by
  rw [product r,Conjugate.split r v D,main_val,Matrix.mul_assoc];rfl

theorem hold (r : Path P U s) (v : Axis V) (D : Finset V) : Hold D (rest v D s) :=
  stable r fun i t => mt (highlight v i).mpr (mem_sdiff.mp t).2

theorem same_rest (v : Axis V) (l : ∀ i, (E i).scope = (s i).scope)
    (q : ∀ i, ¬ Mark s D i → Veil.act (E i) = Veil.act (s i)) :
    rest v D E = rest v D s := by
  have m : active E D 0 v.len = active s D 0 v.len := by simp only [active,l]
  unfold rest
  rw [m]; exact equal fun i t => q _ (mt (highlight v i).mpr (mem_sdiff.mp t).2)

def remainder (w : Path P D s) (v : Axis V) := rest v D s * w.L 0

theorem remainder_split (w : Path P D s) (v : Axis V) (h : Switch P Q D) :
    Split D (remainder w v) :=
  (hold w v D).split.mul fun _ _ x => ((Response.leaves w h).same ((w.valid 0).block x))

theorem remainder_unit (w : Path P D s) (v : Axis V) (h : Switch P Q D) :
    IsUnit (remainder w v).det := by
  rw [remainder,det_mul];exact (hold w v D).unit.mul (Response.leaves w h).unit

theorem switched_unit (w : Path P D s) (v : Axis V) (h : Switch P Q D) :
    IsUnit (Ground.turn D (remainder w v)).det := by
  rw [remainder,(hold w v D).carry,det_mul]
  exact (hold w v D).unit.mul (Response.leaves w h).invertible

theorem transport (w : Path P D s) (v : Axis V) (z : Path Q U E)
    (l : ∀ i, (E i).scope = (s i).scope)
    (q : ∀ i, ¬ Mark s D i → Veil.act (E i) = Veil.act (s i))
    (b : z.L 0 = Response.first w) :
    z.L k = main v D E * Ground.turn D (remainder w v) := by
  rw [factor z v D,same_rest v l q,b,remainder,(hold w v D).carry]

end
end FastLDMI.Conjugate
