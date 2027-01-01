import FastLDMI.Numeric.Entry.Code.CarryBase

/-!
# Charged coordinate prices for the warm start
-/

open Sum LDMI

namespace FastLDMI.Numeric.Entry.Code.Carry

open Expr

variable {K : Type} [Field K] {m i : ℕ}

def skeleton (m i : ℕ) :
    Expr K (fun x : Input m i K => x.1.tree) :=
  (canopy m i).seq (.atom .tree)

def leafSite (m i : ℕ) :
    Expr K (fun x : Input m i K => x.1.site) :=
  (canopy m i).seq (.atom .site)

def high (m i : ℕ) :
    Expr K (fun x : Input m i K => x.1.q) :=
  (canopy m i).seq (.atom .price)

def low (m i : ℕ) : Column K (fun x : Input m i K => x.1.lowPay) := by
  let z := here (K:=K) (Input m i K × Fin m)
  let b := z.l.seq (skeleton m i)
  let len := (b.seq (.atom .len)).get z.r
  let live := (b.seq (.atom .edges)).test z.r
  let val := (.branch live len (.atom .natZero) : Expr K _)
  refine .correct ((val.seq (.atom .fromNat)).minus ((z.l.seq (high m i)).get z.r.inL)) ?_
  intro x
  simp [Canopy.lowPay,extent]

def before (m i : ℕ) : Column K (fun x : Input m i K => x.1.prices) := by
  let z := here (K:=K) (Input m i K × X m i)
  let leg := here (K:=K) ((Input m i K × X m i) × V m)
  let node := here (K:=K) (((Input m i K × X m i) × V m) × Fin m)
  let other := here (K:=K) ((Input m i K × X m i) × (Fin i ⊕ Fin i))
  refine .correct (.either z.r
    (.either leg.r ((node.l.l.l.seq (high m i)).get node.r.inL)
      ((node.l.l.l.pair node.r).seq (low m i)))
    ((other.l.l.seq (high m i)).get other.r.inR)) ?_
  rintro ⟨x,(_|_)|_⟩ <;> rfl

def store (m i : ℕ) :
    Column K (fun x : Input m i K => storagePrice x.1.prices) := by
  let z := here (K:=K) (Input m i K × Storage (V m) (Fin i))
  let left := here (K:=K) ((Input m i K × Storage (V m) (Fin i)) × (X m i ⊕ X m i))
  let right := here (K:=K) ((Input m i K × Storage (V m) (Fin i)) × (Fin i ⊕ Fin i))
  let j := here (K:=K)
    (((Input m i K × Storage (V m) (Fin i)) × (X m i ⊕ X m i)) × X m i)
  let k := here (K:=K)
    (((Input m i K × Storage (V m) (Fin i)) × (Fin i ⊕ Fin i)) × Fin i)
  let u := (j.l.l.l.pair j.r).seq (before m i)
  let v := (k.l.l.l.pair k.r.inL.inR).seq (before m i)
  refine .correct (.either z.r (.either left.r u (u.seq (.atom .negate)))
    (.either right.r v (v.seq (.atom .negate)))) ?_
  rintro ⟨x,(_|_)|(_|_)⟩ <;> rfl

def moved (m i : ℕ) :
    Column K (fun x : Input m i K => transferPrice (support x) x.1.prices) :=
  Column.map (g:=fun x => Entry.locate (support x)) (store m i) (locate m i)

def difference (m i : ℕ) :
    Column K (fun x : Input m i K => Entry.difference (support x) x.1.prices x.2.2) :=
  let z := here (K:=K) (Input m i K × Fin i)
  let p := moved (K:=K) m i
  let a := (z.l.pair z.r.inL.inR).seq p
  let b := (z.l.pair z.r.inR.inR).seq p
  (z.l.r.r.get z.r).minus (a.plus b)

def extra (m i : ℕ) : Column K (fun x : Input m i K =>
    increment (T:=V m) (Entry.difference (support x) x.1.prices x.2.2)) := by
  let z := here (K:=K) (Input m i K × Z m i)
  let idx := here (K:=K) ((Input m i K × Z m i) × (Fin i ⊕ Fin i))
  let j := here (K:=K) (((Input m i K × Z m i) × (Fin i ⊕ Fin i)) × Fin i)
  refine .correct (.either z.r (.const 0)
    (.either idx.r ((j.l.l.l.pair j.r).seq (difference m i)) (.const 0))) ?_
  rintro ⟨x,_|(_|_)⟩ <;> rfl

def prices (m i : ℕ) : Column K (fun x : Input m i K =>
    restored (support x) x.1.prices x.2.2) :=
  (moved m i).plus (extra m i)

end FastLDMI.Numeric.Entry.Code.Carry
