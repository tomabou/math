import FastLDMI.Numeric.Entry.Code.CarryPrices

/-!
# The complete warm-start expression

All preexisting split rows remain shared. Only the terminal positions
need to be written for the numerical tree. Every price and every matrix
cell has an independent charged evaluation, without a dense triangular
solve or construction of a sequence of intermediate matrices.
-/

open Sum LDMI

namespace FastLDMI.Numeric.Entry.Code.Carry

open Expr

variable {K : Type} [Field K] {m i : ℕ}

def positions (m i : ℕ) :
    Column K (fun x : Input m i K => x.1.tree.place x.1.site) := by
  let z := here (K:=K) (Input m i K × X m i)
  let a := z.l.seq ((skeleton m i).seq (.atom .pos))
  let b := z.l.seq (leafSite m i)
  let left := here (K:=K) ((Input m i K × X m i) × V m)
  let right := here (K:=K) ((Input m i K × X m i) × (Fin i ⊕ Fin i))
  let j := here (K:=K) (((Input m i K × X m i) × (Fin i ⊕ Fin i)) × Fin i)
  let read := ((b.useLeft _).useLeft (Fin i)).get j.r
  refine .correct (.either z.r ((a.useLeft _).get left.r) (.either right.r read read)) ?_
  rintro ⟨x,_|(_|_)⟩ <;> rfl

def result (x : Input m i K) :=
  (x.1.restore (support x) x.2.2).rename (forCarry m i)

def tree (m i : ℕ) :
    Expr K (fun x : Input m i K => (result x).tree) := by
  let b := skeleton (K:=K) m i
  let pos := Column.table (Column.change (positions (K:=K) m i) (carrying m i)) (.ix (width m i))
  exact .tree (b.seq (.atom .verts)) (b.seq (.atom .edges))
    (b.seq (.atom .src)) (b.seq (.atom .dst)) (b.seq (.atom .shade))
    (b.seq (.atom .side)) pos (b.seq (.atom .len))

def cell (m i : ℕ) :
    Scalar (fun x : Input m i K => (result x).mat) := by
  let idx := relabel (C:=Fin i) (carrying (K:=K) m i)
  let p := Scalar.change (oriented m i) idx
  exact p

def price (m i : ℕ) :
    Column K (fun x : Input m i K => (result x).prices) := by
  let idx := relabel (C:=Fin i) (carrying (K:=K) m i)
  let p := Column.change (prices m i) idx
  exact p

def program (K : Type) [Field K] (m i : ℕ) :
    Expr K (@result K _ m i) :=
  let k := indices (width m i) i
  .initial (tree m i) (leafSite m i) (Scalar.matrix (cell m i) k) (Column.table (price m i) k)

end FastLDMI.Numeric.Entry.Code.Carry
