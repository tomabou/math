import FastLDMI.Arms.Emit
set_option maxHeartbeats 1200000

/-! # Applying the arms to two sides of a table

An encoder is an actual scalar program for the row map. The cost
below includes construction of the filtered table, all uses of the
encoder and all dense transpositions.
-/
open Finset LDMI Sum Matrix
open scoped Matrix
namespace FastLDMI.Arms.Emit
open FastLDMI.Micro

variable {U V A B K : Type} [Field K] [DecidableEq K] (uu : Axis U) (vv : Axis V)
    {n : ℕ} {f : A × (V → K) → (U → K)}

abbrev RowData (V K : Type) := (V → ℤ) × Matrix V V K

noncomputable def filterPrice (K : Type) [Field K] [DecidableEq K] :
    Code K (160*(vv.len+1)^2)
      (fun x : RowData V K => Polar.tight x.1 x.2) := by
  let q := Code.input K ((RowData V K × V) × V)
  let i := q.first.last
  let j := q.last
  let p := q.first.first.first
  let src := q.first.first.last
  let zero := Code.small K ((RowData V K × V) × V) 0 (by decide)
  let ok := ((p.atIdx vv i).sum (p.atIdx vv j)).same zero
  let item := Code.branch ok (src.entry vv vv i j) (Code.zero K _)
  refine Code.asFunction (Code.cap ((Code.tab vv (Code.tab vv item)).use .matrix) ?_) ?_
  · simp only [Atom.time]; ring_nf; omega
  intro x; ext i j
  simp [Polar.tight_apply]

def rows (f : A × (V → K) → (U → K)) (x : A × Matrix B V K) : Matrix B U K :=
  Matrix.of (fun i => f (x.1,x.2 i))

def trans (K : Type) [Field K] [DecidableEq K] :
    Code K (48*(uu.len+1)*(vv.len+1)) (fun x : Matrix V U K => xᵀ) := by
  let p := Code.input K ((Matrix V U K × U) × V)
  let read := p.first.first.entry vv uu p.last p.first.last
  refine Code.cap ((Code.tab uu (Code.tab vv read)).use .matrix) ?_
  simp only [Atom.time]; ring_nf; omega

def mapRows (bb : Axis B) (c : Code K n f) :
    Code K ((n+64)*(bb.len+1)) (rows (B := B) f) := by
  let p := Code.input K ((A × Matrix B V K) × B)
  let item := (p.first.first.pair ((p.first.last.use .rows).atIdx bb p.last)).seq c
  refine Code.cap ((Code.tab bb item).use .matrix) ?_
  simp only [Atom.time]; ring_nf; omega

def second (f : A × (V → K) → (U → K)) (x : A × Matrix V U K) : Matrix U U K :=
  (rows f (x.1,x.2ᵀ))ᵀ

def finishRows (c : Code K n f) :
    Code K (200*(n+uu.len+vv.len+1)*(uu.len+1)) (second f) := by
  let p := Code.input K (A × Matrix V U K)
  let a := p.first.pair (p.last.seq (trans uu vv K))
  refine Code.cap ((a.seq (mapRows uu c)).seq (trans uu uu K)) ?_
  simp only [Atom.time]; ring_nf
  omega

noncomputable def evaluate (f : A × (V → K) → (U → K)) (x : A × RowData V K) :
    Matrix U U K :=
  second f (x.1,rows f (x.1,Polar.tight x.2.1 x.2.2))

noncomputable def compute (c : Code K n f) :
    Code K (500*(n+uu.len+vv.len+1)*(uu.len+vv.len+1)) (evaluate f) := by
  let p := Code.input K (A × RowData V K)
  let a := (p.first.pair (p.last.seq (filterPrice vv K))).seq (mapRows vv c)
  refine Code.cap ((p.first.pair a).seq (finishRows uu vv c)) ?_
  simp only [Atom.time]; ring_nf
  omega

variable [Fintype V]

def applies (f : A × (V → K) → (U → K)) (x : A) (P : Matrix U V K) :=
  ∀ v, f (x,v) = P *ᵥ v

omit [DecidableEq K] in
theorem evaluate_eq {x : A} {P : Matrix U V K}
    (h : applies f x P) (d : RowData V K) :
    evaluate f (x,d) = gram P (Polar.tight d.1 d.2) := by
  let B := Polar.tight d.1 d.2
  have e : rows f (x,B) = B * Pᵀ := by
    ext i j
    change f (x,B i) j = _
    rw [h]
    exact dotProduct_comm _ _
  rw [evaluate,second,gram_eq]
  change (rows f (x,(rows f (x,B))ᵀ))ᵀ = _
  rw [e]
  ext i j
  change f (x,(B * Pᵀ)ᵀ j) i = _
  rw [h]
  rfl

end FastLDMI.Arms.Emit
