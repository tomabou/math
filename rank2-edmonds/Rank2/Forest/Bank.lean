import Rank2.Forest.Branch
import Rank2.Forest.Ratio

/-! A bank of scalar accessors. Each slot carries its cost and height
bound. Materialization or reuse of a row handle is explicit. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run

abbrev Bank (A : Wire) (I J : Type) := I → J → Code A Scalar

variable {I J T U K : Type} [Field K] [DecidableEq K] {A B : Wire}
    {x : A K} {y : B K} {g : Gauge K} {w v h b : ℕ}
    {M N : Matrix I J K} {D : Matrix J T K} {a c : Bank A I J}
    {d : Bank A J T}

def Delivers (g : Gauge K) (a : Bank A I J) (x : A K)
    (M : Matrix I J K) (w h : ℕ) :=
  ∀ i j, Gives g (a i j) x (M i j) w h

theorem Delivers.weaken (ha : Delivers g a x M w h) (hw : w ≤ v) (hh : h ≤ b) :
    Delivers g a x M v b := fun i j => (ha i j).weaken hw hh

theorem Delivers.small (ha : Delivers g a x M w h) : Small g h M :=
  fun i j => (ha i j).small

theorem Delivers.rows (ha : Delivers g a x M w h) (r : U → I) (s : T → J) :
    Delivers g (fun i j => a (r i) (s j)) x (M.submatrix r s) w h :=
  fun i j => ha (r i) (s j)

theorem Delivers.zero : Delivers g (fun _ _ => .lit false) x (0 : Matrix I J K) 1 2 :=
  fun _ _ => Gives.zero ..
namespace Bank

def add (a c : Bank A I J) : Bank A I J := fun i j => .add (a i j) (c i j)
def sub (a c : Bank A I J) : Bank A I J := fun i j => .sub (a i j) (c i j)
def scale (z : Code A Scalar) (a : Bank A I J) : Bank A I J :=
  fun i j => .mul z (a i j)
def mul [Fintype J] (a : Bank A I J) (d : Bank A J T) : Bank A I T :=
  fun i k => sumF fun j => .mul (a i j) (d j k)
def outer (a : Bank A I Unit) (d : Bank A Unit J) : Bank A I J :=
  fun i j => .mul (a i ()) (d () j)
def pull (p : Code B A) (a : Bank A I J) : Bank B I J :=
  fun i j => .seq p (a i j)

end Bank

theorem Delivers.add (ha : Delivers g a x M w h) (hc : Delivers g c x N v b) :
    Delivers g (Bank.add a c) x (M+N) (w+(v+1)) (h+b+3) :=
  fun i j => (ha i j).add (hc i j)

theorem Delivers.sub (ha : Delivers g a x M w h) (hc : Delivers g c x N v b) :
    Delivers g (Bank.sub a c) x (M-N) (w+(v+1)) (h+b+3) :=
  fun i j => (ha i j).sub (hc i j)

theorem Delivers.scale (ha : Delivers g a x M w h) {p : Code A Scalar} {z : K}
    (hp : Gives g p x z v b) :
    Delivers g (Bank.scale p a) x (z • M) (v+(w+1)) (b+h+2) :=
  fun i j => hp.mul (ha i j)
theorem Delivers.mul [Fintype J] (ha : Delivers g a x M w h)
    (hd : Delivers g d x D v b) :
    Delivers g (Bank.mul a d) x (M * D)
      (Fintype.card J*(w+(v+1)+1)+1) (Fintype.card J*(h+b+2+3)+2) := by
  intro i k
  rw [Matrix.mul_apply]
  exact Gives.sumF fun j => (ha i j).mul (hd j k)

theorem Delivers.outer {a : Bank A I Unit} {d : Bank A Unit J}
    {M : Matrix I Unit K} {D : Matrix Unit J K}
    (ha : Delivers g a x M w h) (hd : Delivers g d x D v b) :
    Delivers g (Bank.outer a d) x (M * D) (w+(v+1)) (h+b+2) := by
  intro i k
  rw [mul_unit]
  exact (ha i ()).mul (hd () k)

theorem Delivers.pull (ha : Delivers g a x M w h) {p : Code B A}
    (hp : Meets (p.run (height g) y) x v b) :
    Delivers g (Bank.pull p a) y M (v+w) (max b h) :=
  fun i j => Gives.seq hp (ha i j)

theorem Delivers.before (ha : Delivers g a x M w h) (y : B K) :
    Delivers g (Bank.pull .fst a) (x,y) M w h := by
  have hf : Meets ((Code.fst (A := A) (B := B)).run (height g) (x,y)) x 0 0 := by
    simp [run,Meets,Run.pure]
  exact (ha.pull hf).weaken (by omega) (by omega)

theorem Delivers.pack [Fintype I] [Fintype J] (ha : Delivers g a x M w h) :
    Reads g (matrix a) x M (matCost (Fintype.card I) (Fintype.card J) w) h :=
  matrix_meets fun i j => (ha i j).meets
theorem Delivers.read [Fintype I] [Fintype J] {p : Code A (Mat I J)}
    (hp : Reads g p x M w h) (hm : Small g h M) :
    Delivers g (Code.get p) x M (w+4) h :=
  fun i j => ⟨Code.get_meets i j hp,hm i j⟩

theorem Delivers.saved [Fintype I] [Fintype J] (hm : Small g h M) (x : A K) :
    Delivers g (Code.get (Code.snd (A := A) (B := Mat I J))) (x,M) M 4 h :=
  Delivers.read (w := 0) (by simp [Reads,run,Meets,Run.pure]; rfl) hm

end Rank2.Forest
