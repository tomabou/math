import SCGCD
import Model

/-!
# Base-field programs for univariate arithmetic

All scalar operations in this file are over the input field. A coefficient
buffer has d+1 cells. We use sums of guarded scalar operations as bounded
scans. This slightly redundant implementation keeps indexing uniform at the
two capacities d and 2d, including d=0.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Scalar
open Polynomial
open scoped Classical

local instance (K : Type) [Field K] : Height K := trivialHeight K

/-- Cost certificates for total functions of raw buffers. Correctness as
fraction operations is proved separately, on represented field values. -/
abbrev Total (K : Type) [Field K] {X Y : Type} [Carrier K X] [Carrier K Y]
    (f : X → Y) (a : ℕ) := Cert K (fun _ => True) f a

namespace Total

variable {K : Type} [Field K] {X Y Z : Type} [Carrier K X] [Carrier K Y] [Carrier K Z]
  {f : X → Y} {g : Y → Z} {a b c d : ℕ}

def arg (K : Type) [Field K] (X : Type) [Carrier K X] : Total K (fun x : X => x) 1 :=
  Cert.id

def feed (h : Total K f a) (k : Total K g b) :
    Total K (fun x => g (f x)) (a+b+1) := h.thenDo k (fun _ _ => trivial)

def choose {p : X → Bool} {y z : X → Y} (h : Total K p a) (hy : Total K y b)
    (hz : Total K z c) :
    Total K (fun x => if p x then y x else z x) (a+b+c+1) :=
  h.branch (hy.restrict (fun _ _ => trivial)) (hz.restrict (fun _ _ => trivial))

def table {u : X × Fin (d+1) → K} (h : Total K u a) :
    Total K (fun x i => u (x,i)) ((d+2)*(a+3)) :=
  (Cert.tab (f := fun x i => u (x,i)) h).weaken (by
    simp only [Fintype.card_fin,Index.width_fin,Nat.add_assoc]; exact le_rfl)

def sumK {u : X × Fin (d+1) → K} (h : Total K u a) :
    Total K (fun x => ∑ i, u (x,i)) ((d+2)*(a+4)) :=
  (Cert.sum (f := fun x i => u (x,i)) (s := 0) h (fun _ _ _ => le_rfl)).weaken (by
    simp only [Fintype.card_fin,Index.width_fin,Nat.add_assoc]; exact le_rfl)

def sumNat {u : X × Fin (d+1) → ℕ} (h : Total K u a) :
    Total K (fun x => ∑ i, u (x,i)) ((d+2)*(a+4)) :=
  (Cert.sumN (f := fun x i => u (x,i)) h).weaken (by
    simp only [Fintype.card_fin,Index.width_fin,Nat.add_assoc]; exact le_rfl)

def iterateCert (n : ℕ) {s : X × Y → Y} (init : Total K f a) (body : Total K s b) :
    Total K (fun x => (fun y => s (x,y))^[n] (f x)) (a+(n+1)*(b+2)) :=
  Cert.loop (step := fun x y => s (x,y)) n (fun _ _ _ => True) init
    (fun _ _ => trivial) (body.restrict (fun _ _ => trivial)) (fun _ _ _ _ _ _ => trivial)

end Total

namespace Dense
open Total

variable (K : Type) [Field K] (d : ℕ)

def get : Total K (fun t : Coeff K d × ℕ => (poly t.1).coeff t.2) (64*(d+2)) := by
  let z := arg K ((Coeff K d × ℕ) × Fin (d+1))
  let cond := z.snd.val.eqN z.fst.snd
  let entry := z.fst.fst.read z.snd
  let prog := sumK (choose cond entry Cert.zero)
  refine (prog.congr ?_).weaken (by ring_nf; omega)
  intro t _
  simp [poly_get]

def tail : Total K (fun t : Coeff K d × ℕ => tailCount t.1 t.2) (64*(d+2)) := by
  let z := arg K ((Coeff K d × ℕ) × Fin (d+1))
  let before := z.snd.val.lt z.fst.snd
  let entry := z.fst.fst.read z.snd
  let test := entry.isZero (s := 0) (fun _ _ => le_rfl)
  let present := choose test (Cert.num 0) (Cert.num 1)
  let prog := sumNat (choose before (Cert.num 0) present)
  refine (prog.congr ?_).weaken (by ring_nf; omega)
  intro t _
  simp [tailCount]

def zeroTest : Total K (fun u : Coeff K d => decide (poly u = 0)) (80*(d+2)) := by
  let z := arg K (Coeff K d)
  let prog := (feed (z.pair (Cert.num 0)) (tail K d)).eqN (Cert.num 0)
  refine (prog.congr ?_).weaken (by ring_nf; omega)
  intro u _
  simp [tail_zero]

def degree : Total K (fun u : Coeff K d => (poly u).natDegree) (128*(d+2)^2) := by
  let z := arg K (Coeff K d × Fin (d+1))
  let threshold := z.snd.val.plus (Cert.num 1)
  let count := feed (z.fst.pair threshold) (tail K d)
  let prog := sumNat (choose (count.eqN (Cert.num 0)) (Cert.num 0) (Cert.num 1))
  refine (prog.congr ?_).weaken (by ring_nf; omega)
  intro u _
  rw [degree_count]
  simp

def lead : Total K (fun u : Coeff K d => (poly u).leadingCoeff) (256*(d+2)^2) := by
  let z := arg K (Coeff K d)
  exact (feed (z.pair (degree K d)) (get K d)).weaken (by ring_nf; omega)

def mono : Total K (fun t : ℕ × K => buf d (monomial t.1 t.2)) (64*(d+2)) := by
  let z := arg K ((ℕ × K) × Fin (d+1))
  let prog := table (choose (z.fst.fst.eqN z.snd.val) z.fst.snd Cert.zero)
  refine (prog.congr ?_).weaken (by ring_nf; omega)
  intro t _
  funext i
  simp [buf,coeff_monomial]

def blank : Total K (fun _ : Fraction K d => (0 : Coeff K d)) (64*(d+2)) :=
  (table (d := d) (X := Fraction K d) (K := K) Cert.zero).weaken (by ring_nf; omega)

def plus : Total K (fun t : Fraction K d => t.1+t.2) (64*(d+2)) := by
  let z := arg K (Fraction K d × Fin (d+1))
  let x := z.fst.fst.read z.snd
  let y := z.fst.snd.read z.snd
  exact (table (x.add y (s := 0) (t := 0) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl))).weaken (by ring_nf; omega)

def minus : Total K (fun t : Fraction K d => t.1-t.2) (64*(d+2)) := by
  let z := arg K (Fraction K d × Fin (d+1))
  let x := z.fst.fst.read z.snd
  let y := z.fst.snd.read z.snd
  exact (table (x.sub y (s := 0) (t := 0) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl))).weaken (by ring_nf; omega)

def negate : Total K (fun u : Coeff K d => -u) (64*(d+2)) := by
  let z := arg K (Coeff K d × Fin (d+1))
  exact (table ((z.fst.read z.snd).neg (s := 0) (fun _ _ => le_rfl))).weaken
    (by ring_nf; omega)

/-- The two nested sums run over input cells. The outer table writes
every output cell. -/
def times (out : ℕ) (h : out ≤ d+d) :
    Total K (fun t : Fraction K d => product out t.1 t.2) (256*(d+2)^3) := by
  let z := arg K (((Fraction K d × Fin (out+1)) × Fin (d+1)) × Fin (d+1))
  let i := z.fst.snd
  let j := z.snd
  let k := z.fst.fst.snd
  let x := z.fst.fst.fst.fst.read i
  let y := z.fst.fst.fst.snd.read j
  let v := x.mul y (s := 0) (t := 0) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  let matchIdx := (i.val.plus j.val).eqN k.val
  let prog := table (sumK (sumK (choose matchIdx v Cert.zero)))
  refine (prog.congr ?_).weaken ?_
  · intro t _
    funext i
    simp [product_apply]
  · refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 2)).trans ?_
    ring_nf
    omega

def quotientTerm : Total K (fun t : Fraction K d => cutTerm t.1 t.2)
    (1024*(d+2)^2) := by
  let z := arg K (Fraction K d)
  let shift := (feed z.fst (degree K d)).minus (feed z.snd (degree K d))
  let top := feed z.fst (lead K d)
  let bot := feed z.snd (lead K d)
  let c := top.div bot (s := 0) (t := 0) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  exact (feed (shift.pair c) (mono K d)).weaken (by ring_nf; omega)

def divBody : Total K (fun t : Coeff K d × Fraction K d => divStep t.1 t.2)
    (2048*(d+2)^3) := by
  let z := arg K (Coeff K d × Fraction K d)
  let b := z.fst
  let r := z.snd.snd
  let isDone := (feed r (degree K d)).lt (feed b (degree K d))
  let t := feed (r.pair b) (quotientTerm K d)
  let bt := feed (b.pair t) (times K d d (Nat.le_add_right _ _))
  let q' := feed (z.snd.fst.pair t) (plus K d)
  let r' := feed (r.pair bt) (minus K d)
  let prog := choose (feed b (zeroTest K d)) z.snd
    (choose (feed r (zeroTest K d)) z.snd (choose isDone z.snd (q'.pair r')))
  refine (prog.congr ?_).weaken (by ring_nf; omega)
  intro u _
  simp [divStep]

def division : Total K (fun t : Fraction K d => divide t.1 t.2) (4096*(d+2)^4) := by
  let z := arg K (Fraction K d)
  let p := arg K (Fraction K d × Fraction K d)
  let step := feed (p.fst.snd.pair p.snd) (divBody K d)
  let init := (blank K d).pair z.fst
  exact (iterateCert (d+1) init step).weaken (by ring_nf; omega)

def gcdBody : Total K (@gcdStep K _ d) (8192*(d+2)^4) := by
  let z := arg K (Fraction K d)
  let check := feed z.snd (zeroTest K d)
  let prog := choose check z (z.snd.pair (division K d).snd)
  refine (prog.congr ?_).weaken (by ring_nf; omega)
  intro p _
  simp [gcdStep]

def gcdBuf : Total K (@common K _ d) (16384*(d+2)^5) := by
  let z := arg K (Fraction K d)
  let p := arg K (Fraction K d × Fraction K d)
  let run := iterateCert (d+1) z (feed p.snd (gcdBody K d))
  exact run.fst.weaken (by ring_nf; omega)

def reduction : Total K (@reduce K _ d) (65536*(d+2)^5) := by
  let z := arg K (Fraction K d)
  let g := gcdBuf K d
  let a := (feed (z.fst.pair g) (division K d)).fst
  let b := (feed (z.snd.pair g) (division K d)).fst
  exact (a.pair b).weaken (by ring_nf; omega)

def resizeOne (out : ℕ) :
    Total K (fun u : Coeff K d => buf out (poly u)) (128*(out+2)*(d+2)) := by
  let z := arg K (Coeff K d × Fin (out+1))
  exact (table (feed (z.fst.pair z.snd.val) (get K d))).weaken (by ring_nf; omega)

def norm : Total K (@normalize K _ (d+d) d) (70000*(d+d+2)^5) := by
  let z := arg K (Fraction K (d+d))
  let cut := resizeOne K (d+d) d
  let shrink := (feed z.fst cut).pair (feed z.snd cut)
  exact (feed (reduction K (d+d)) shrink).weaken (by ring_nf; omega)

end Dense
end BoundedRank.Scalar
