import FastLDMI.Sweep.Scheme

/-!
# Scalar gathers in the two product orientations

A selection map is a stored array of scalar indices. Each lookup reads
its own index, the array reference and the selected entry. Matrix reads
use two levels of reference.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}

def rowCost (m n t : ℕ) := loopCost m (loopCost n t)

def small (S : Scheme K k n) : Result (Rect K k n) :=
  let z := tabulate (Bound.given k) fun i => tabulate (Bound.given n) fun j =>
    ⟨if S.broad i then 0 else S.rho i j,1+1+1+1+1+1+1+1+1+1⟩
  ⟨Matrix.of z.value,z.cost⟩

def requested (X : Rect K k n) (q : Fin p → Fin n) : Result (Rect K p k) :=
  let z := tabulate (Bound.given p) fun i => tabulate (Bound.given k) fun j =>
    ⟨X j (q i),1+1+1+1+1+1+1⟩
  ⟨Matrix.of z.value,z.cost⟩

def longer (X : Rect K k n) (f : Fin r → Fin k) : Result (Rect K n r) :=
  let z := tabulate (Bound.given n) fun i => tabulate (Bound.given r) fun j =>
    ⟨X (f j) i,1+1+1+1+1+1+1⟩
  ⟨Matrix.of z.value,z.cost⟩

def shorter (X : Rect K k n) (f : Fin r → Fin k) (q : Fin p → Fin n) :
    Result (Rect K r p) :=
  let z := tabulate (Bound.given r) fun i => tabulate (Bound.given p) fun j =>
    ⟨X (f i) (q j),1+1+1+1+1+1+1+1+1⟩
  ⟨Matrix.of z.value,z.cost⟩

def mix (A : Rect K p n) (B : Rect K n p) (X Y : Rect K n p) : Result (Rect K p n) :=
  let z := tabulate (Bound.given p) fun i => tabulate (Bound.given n) fun j =>
    ⟨(A i j + X j i) - (B j i + Y j i),5+5+5+5+1+1+1⟩
  ⟨Matrix.of z.value,z.cost⟩

theorem small_eq (S : Scheme K k n) : small S = ⟨S.narrow,rowCost k n 10⟩ := by
  simp only [small,tabulate_uniform]
  rfl

omit [Field K] in
theorem requested_eq (X : Rect K k n) (q : Fin p → Fin n) :
    requested X q = ⟨(pickCols X q)ᵀ,rowCost p k 7⟩ := by
  simp only [requested,tabulate_uniform]; rfl

omit [Field K] in
theorem longer_eq (X : Rect K k n) (f : Fin r → Fin k) :
    longer X f = ⟨(draw X f)ᵀ,rowCost n r 7⟩ := by
  simp only [longer,tabulate_uniform]; rfl

omit [Field K] in
theorem shorter_eq (X : Rect K k n) (f : Fin r → Fin k) (q : Fin p → Fin n) :
    shorter X f q = ⟨pickCols (draw X f) q,rowCost r p 9⟩ := by
  simp only [shorter,tabulate_uniform]; rfl

theorem mix_eq (A : Rect K p n) (B : Rect K n p) (X Y : Rect K n p) :
    mix A B X Y = ⟨combine A B X Y,rowCost p n 23⟩ := by
  simp only [mix,tabulate_uniform]; rfl

def dense (d : Bank) (X Y : Rect K k n) (f : Fin r → Fin k) (q : Fin p → Fin n) :
    Result (Rect K n p) :=
  let a := longer X f
  let b := shorter Y f q
  let z := TimeSplit.run d a.value b.value
  ⟨Matrix.of z.value,1+a.cost+1+b.cost+1+z.cost⟩

def denseCost (d : Bank) (K : Type) [Field K] (n r p : ℕ) :=
  1 + rowCost n r 7 + 1 + rowCost r p 9 + 1 + TimeSplit.time d K n r p

theorem dense_eq (g : d.Good) (X Y : Rect K k n) (f : Fin r → Fin k) (q : Fin p → Fin n) :
    dense d X Y f q =
      ⟨(draw X f)ᵀ * pickCols (draw Y f) q,denseCost d K n r p⟩ := by
  simp only [dense,longer_eq,shorter_eq,run_eq g]
  rfl

end
end FastLDMI.Sweep
