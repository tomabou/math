import FastLDMI.Frontier.Storage

/-!
# Two quadratic loops for the returned self-contact

The first builds a row product and removes the hub row and column of
the self-contact. The second applies the two rank-one corrections.
-/

namespace FastLDMI.Polar.Frontier.Storage

open Numeric.Entry.Code Numeric.Entry.Code.Expr
open Matrix
open scoped Matrix

noncomputable section
variable {K A : Type} [Field K] {m : ℕ}

abbrev Input (m : ℕ) (K : Type) := Raw m K × Square m K

def rowProduct (u : Input m K) (j : Fin m) :=
  ∑ k, u.2 u.1.2.1 k * u.1.2.2.1 k j

def first (u : Input m K) := clean u.1.2.1 u.2 + u.1.2.2.2

def product (K : Type) [Field K] (m : ℕ) :
    Expr K (rowProduct (K:=K) (m:=m)) := by
  let x := here (K:=K) ((Input m K × Fin m) × Fin m)
  let b := x.l.l.l.r.l
  let H := x.l.l.r
  let L := x.l.l.l.r.r.l
  exact tab (.sum (emul (cell H b x.r) (cell L x.r x.l.r)))

def initial (K : Type) [Field K] (m : ℕ) : Expr K (first (K:=K) (m:=m)) := by
  let x := here (K:=K) ((Input m K × Fin m) × Fin m)
  let i := x.l.r
  let j := x.r
  let b := x.l.l.l.r.l
  let H := x.l.l.r
  let W := x.l.l.l.r.r.r
  let a := Expr.branch (b.eq j (.ix m)) (.one _) (.zero _)
  let c := Expr.branch (b.eq i (.ix m)) (.one _) (.zero _)
  let u := emul (eneg (cell H b i)) a
  let v := emul c (eneg (cell H b j))
  refine mat (.correct (eadd (.sub (cell H i j) (.sub u v)) (cell W i j)) ?_)
  intro t
  simp [first,clean,spoke,vecMulVec_apply,Star.delta]
  split <;> simp

def newLinear (z : Input m K × (Fin m → K)) : Square m K :=
  Matrix.of fun i j => z.1.1.2.2.1 i j + if z.1.1.2.1 = i then z.2 j else 0

def linear (K : Type) [Field K] (m : ℕ) :
    Expr K (fun u : Input m K => ((read u.1).absorb u.2).linear) := by
  let x := here (K:=K) (((Input m K × (Fin m → K)) × Fin m) × Fin m)
  let i := x.l.r
  let j := x.r
  let u := x.l.l.l
  let b := u.l.r.l
  let L := u.l.r.r.l
  let rv := x.l.l.r
  let t := Expr.branch (b.eq i (.ix m)) (rv.get j) (.zero _)
  have e : Expr K (newLinear (m:=m) (K:=K)) :=
    mat (.correct (eadd (cell L i j) t) (by intro t; simp [newLinear]))
  refine .correct (.save (product K m) e) ?_
  intro u
  ext i j
  simp [newLinear,Packet.absorb,read,fork_row,rowProduct]

def newSkew (z : Input m K × Square m K) : Square m K :=
  adjust z.1.1.2.1 (z.1.2 z.1.1.2.1) z.2

def skew (K : Type) [Field K] (m : ℕ) :
    Expr K (fun u : Input m K => ((read u.1).absorb u.2).skew) := by
  let x := here (K:=K) (((Input m K × Square m K) × Fin m) × Fin m)
  let i := x.l.r
  let j := x.r
  let u := x.l.l.l
  let b := u.l.r.l
  let H := u.r
  let B := x.l.l.r
  let w := emul (cell H b i) (cell B b j)
  let v := emul (cell B b i) (cell H b j)
  let t := eadd (.sub (cell B i j) w) v
  exact .save (initial K m) (mat (f:=newSkew) t)

def update (K : Type) [Field K] (m : ℕ) :
    Expr K (fun x : Input m K => store ((read x.1).absorb x.2)) :=
  let x := here (K:=K) (Input m K)
  .pair x.l.l (.pair x.l.r.l (.pair (linear K m) (skew K m)))

end
end FastLDMI.Polar.Frontier.Storage
