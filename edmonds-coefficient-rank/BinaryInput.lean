import AlgorithmRational
import BinaryPad

/-!
# An explicit path from binary input arrays to working storage

A matrix is read cell by cell. The input to the binary program is just
the normal signed numerator and positive denominator of each scalar.
The extra digits needed for rational arithmetic are added by Binary.Input.pad.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.Binary.Input
open BoundedRank.Algorithm

local instance : Height (ZMod 2) := trivialHeight (ZMod 2)

variable {r c n H w : ℕ}

def inputMatrix (w : ℕ) (A : Mat r c ℚ) := A.map (pack w)

def input (w : ℕ) (x : Algorithm.Input r c n ℚ) : Algorithm.Input r c n (Cell w) :=
  (inputMatrix w x.1,fun i => inputMatrix w (x.2 i))

def matrixCost (r c H : ℕ) := (r*c+1)*(1+padCost H+3+2)
def coeffCost (r c n H : ℕ) := (n+1)*(1+matrixCost r c H+1+2)
def cost (r c n H : ℕ) := 1+matrixCost r c H+(1+coeffCost r c n H)+1

def matrix (r c w H : ℕ) :
    Code (ZMod 2) (Mat r c (Cell w)) (Mat r c (Fraction H)) :=
  .mat (.seq .getM (pad w H).code)

def coeff (r c n w H : ℕ) :
    Code (ZMod 2) (Coeff r c n (Cell w)) (Coeff r c n (Fraction H)) :=
  .tab (.seq .read (matrix r c w H))

def program (r c n w H : ℕ) :
    Code (ZMod 2) (Algorithm.Input r c n (Cell w)) (Algorithm.Input r c n (Fraction H)) :=
  .two (.seq .fst (matrix r c w H)) (.seq .snd (coeff r c n w H)) .arg

theorem matrix_spec {A : Mat r c ℚ} (hp : ∀ i j, ratBits (A i j) ≤ w) (fit : w ≤ H) :
    ((matrix r c w H).run (inputMatrix w A)).Good
      (fun B => ∀ i j, Rep (A i j) (B i j)) (matrixCost r c H) 0 := by
  let p : Code (ZMod 2) (Mat r c (Cell w) × Fin r × Fin c) (Fraction H) :=
    .seq .getM (pad w H).code
  let f := fun i : Fin r × Fin c => p.run (inputMatrix w A,i)
  have b (i : Fin r × Fin c) : (f i).Good (Rep (A i.1 i.2)) (1+padCost H) 0 :=
    Outcome.Good.follow (Outcome.good_tick (P := fun _ : Cell w => True)
      (x := pack w (A i.1 i.2)) trivial le_rfl)
      ((pad w H).good (x := pack w (A i.1 i.2)) (represents (hp _ _) fit))
  have t := Outcome.good_table (ι := Fin r × Fin c) (body := f)
    (Q := fun i => Rep (A i.1 i.2)) (b := 1+padCost H) (h := 0)
    (scale := 1) le_rfl (fun i => by rw [Nat.mul_one]; exact b i)
  rw [Nat.mul_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at t
  exact ⟨fun i j => t.ok (i,j),t.time,t.height⟩

theorem coeff_spec {D : Coeff r c n ℚ} (hp : ∀ k i j, ratBits (D k i j) ≤ w)
    (fit : w ≤ H) :
    ((coeff r c n w H).run (fun k => inputMatrix w (D k))).Good
      (fun B => ∀ k i j, Rep (D k i j) (B k i j)) (coeffCost r c n H) 0 := by
  let p : Code (ZMod 2) (Coeff r c n (Cell w) × Fin n) (Mat r c (Fraction H)) :=
    .seq .read (matrix r c w H)
  let f := fun k => p.run (fun j => inputMatrix w (D j),k)
  have b (k : Fin n) : (f k).Good (fun B => ∀ i j, Rep (D k i j) (B i j)) (1+matrixCost r c H) 0 :=
    Outcome.Good.follow (Outcome.good_tick (P := fun _ : Mat r c (Cell w) => True)
      (x := inputMatrix w (D k)) trivial le_rfl) (matrix_spec (hp k) fit)
  have t := Outcome.good_table (ι := Fin n) (body := f)
    (Q := fun k B => ∀ i j, Rep (D k i j) (B i j)) (b := 1+matrixCost r c H) (h := 0)
    (scale := 1) le_rfl (fun k => by rw [Nat.mul_one]; exact b k)
  rw [Nat.mul_one,Fintype.card_fin] at t
  exact t

theorem spec {x : Algorithm.Input r c n ℚ} (hp : InputBits w x) (fit : w ≤ H) :
    ((program r c n w H).run (input w x)).Good
      (Carrier.rel (@Rep H) x) (cost r c n H) 0 := by
  have a := (Outcome.good_tick (x := inputMatrix w x.1) (h := 0)
    (P := fun _ => True) trivial le_rfl).follow (matrix_spec hp.1 fit)
  have b := (Outcome.good_tick (x := fun i => inputMatrix w (x.2 i)) (h := 0)
    (P := fun _ => True) trivial le_rfl).follow (coeff_spec hp.2 fit)
  exact (a.follow b).follow (Outcome.good_tick
    (P := Carrier.rel (@Rep H) x) (x := (_, _)) ⟨a.ok,b.ok⟩ le_rfl)

def gauge (r c n : ℕ) (X : Type) : Gauge (Algorithm.Input r c n X) :=
  .prod (.mat .blank) (.tab (.mat .blank))

theorem safe (r c n w H : ℕ) :
    (program r c n w H).Safe (gauge r c n (Cell w)) (gauge r c n (Fraction H)) := by
  have mat : (matrix r c w H).Safe (.mat .blank) (.mat .blank) :=
    .mat (.seq .getM ((pad w H).safe .blank))
  have vec : (coeff r c n w H).Safe (.tab (.mat .blank)) (.tab (.mat .blank)) :=
    .tab (.seq .read mat)
  exact .two (.seq .fst mat) (.seq .snd vec) .arg

theorem cost_poly {Y : Type} {s R C N B : Y → ℕ} (hr : PBound s R) (hc : PBound s C)
    (hn : PBound s N) (hb : PBound s B) :
    PBound s (fun y => cost (R y) (C y) (N y) (B y)) := by
  let k := fun i => PBound.const (s := s) i
  have padPoly := ((k 2).mul (((k 5).mul (((k 2).mul hb).add (k 2))).add (k 1))).add (k 12)
  have mat := ((hr.mul hc).add (k 1)).mul ((((k 1).add padPoly).add (k 3)).add (k 2))
  have vec := (hn.add (k 1)).mul ((((k 1).add mat).add (k 1)).add (k 2))
  exact (((k 1).add mat).add ((k 1).add vec)).add (k 1)

end BoundedRank.Binary.Input
