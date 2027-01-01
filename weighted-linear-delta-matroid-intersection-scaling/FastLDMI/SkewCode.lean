import FastLDMI.SkewInput
import LDMI.Compile

/-!
# Unit-cost programs for skew-to-alternating conversion

A matrix is accessed only through scalar reads. A table translating extended
indices to old indices is materialized *before* the nested tabulation of matrix
entries. Even on the instruction set with no constant-time Fin.castSucc primitive,
all input and output transformations therefore take at most quadratic work.
-/

namespace FastLDMI.Skew.CodeGen
open LDMI LDMI.Prog
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 800000

variable {K W E V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
variable {m : Scale K W} {x y n : ℕ}

def scalarCode (m : Scale K W) : Prog m 0 60 (fun x : K => scalar K x) := by
  let u := Prog.one m K
  let v := arg m K
  exact ((u.add u).isZero.ite (v.mul v) v).fit _ _

def entry (r : Range m V) : Prog m 0 600
    (fun z : Mat V K × Option V × Option V => lift z.1 z.2.1 z.2.2) := by
  let T := Mat V K × Option V × Option V
  let z := arg m T
  let a := arg m (T × V)
  let e := arg m ((T × V) × V)
  let d := a.fst.fst.cell r a.snd a.snd
  let p := e.fst.fst.fst
  let v := e.fst.snd
  let w := e.snd
  let q := ((p.cell r v w).seq (scalarCode m)).sub
    ((p.cell r v v).mul (p.cell r w w))
  let l := z.snd.snd.casesOpt (Prog.zero m _) d.neg
  let h := a.fst.snd.snd.casesOpt d q
  refine ((z.snd.fst.casesOpt l h).fit _ _).congr ?_
  rintro ⟨A, (_|i), (_|j)⟩ <;> rfl

private theorem findIndex (i : Fin (x+1)) (l : List (Fin x)) (a : Option (Fin x)) :
    l.foldl (fun p j => if i.val = j.val then some j else p) a =
      if ∃ j ∈ l, i.val = j.val then oldIndex i else a := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons, ih]
    by_cases h : i.val = j.val
    · have eq : i = j.castSucc := Fin.ext h
      subst i
      simp
    · simp [h]

/-- The scan can return none even when the old range is empty. -/
def lookup (v : Range m (Fin x)) : Prog m 1 110 (fun i : Fin (x+1) => oldIndex i) := by
  let z := arg m (Fin (x+1) × Option (Fin x) × Fin x)
  let body := (z.fst.val.eqN z.snd.snd.val).ite z.snd.snd.yes z.snd.fst
  let init := no m (Fin (x+1)) (Fin x)
  refine ((init.scan body v (SpaceOf.idx v).opt).fit _ _).congr fun i => ?_
  rw [findIndex]
  rcases i.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
  · rw [if_pos ⟨j, v.axis.contains j, rfl⟩]
  · simp

def address (v : Range m (Fin x)) (E : Type) :
    Prog m 1 200 (index (E := E) (x := x)) := by
  let l := ((arg m E).left (Fin x)).yes
  let r := (lookup v).mapOpt ((last m (Fin (x+1)) (Fin x)).right E)
  refine ((l.either r).fit _ _).congr fun i => ?_
  cases i <;> rfl

variable (v : Range m (Fin x)) (old : Range m (E ⊕ Fin x)) (new : Range m (E ⊕ Fin (x+1)))

/-- Store addresses once. The entry code gets two table lookups per iteration. -/
def matrix : Prog m 2 1100 (fun A : Mat (E ⊕ Fin x) K => extend A) := by
  let V := E ⊕ Fin x
  let U := E ⊕ Fin (x+1)
  let T := Mat V K
  let table := ((last m T U).seq (address v E)).tab new
  let z := arg m (((T × (U → Option V)) × U) × U)
  let idx := z.fst.fst.snd
  let i := idx.get new z.fst.snd
  let j := idx.get new z.snd
  let a := (z.fst.fst.fst.pair (i.pair j)).seq (entry old)
  exact (table.put ((a.tab new).tab new)).fit _ _

variable [DecidableEq E] [Fintype E]

def twist : Prog m 2 400 (fun T : Finset (E ⊕ Fin x) => expose T) := by
  let V := E ⊕ Fin x
  let U := E ⊕ Fin (x+1)
  let T := Finset V × U
  let z := arg m (T × V)
  let read := (z.snd.mem old z.fst.fst).flag
  let i := (last m (Finset V) U).seq (address v E)
  let b := i.casesOpt (lit m T false) read
  refine (b.test.mask new (S := expose) ?_).fit _ _
  intro s j
  rw [mem_expose]

def leftAxis (K W : Type) (n x y : ℕ) :
    Range (scale K W n x y) (Fin n ⊕ Fin (x+1)) := by
  let a := Axis.fin n ⟨1,0,0,0⟩
  let b := Axis.fin (x+1) ⟨0,1,0,1⟩
  exact ⟨a.sum b, ⟨⟨1, 1, 0, 1⟩, by
    norm_num [Axis.length_eq, Fintype.card_sum, Coefficients.eval, scale]; omega⟩, by
    norm_num [a, b, Axis.fits, Coefficients.eval, scale]⟩

def rightAxis (K W : Type) (n x y : ℕ) :
    Range (scale K W n x y) (Fin n ⊕ Fin (y+1)) := by
  let a := Axis.fin n ⟨1,0,0,0⟩
  let b := Axis.fin (y+1) ⟨0,0,1,1⟩
  exact ⟨a.sum b, ⟨⟨1, 0, 1, 1⟩, by
    norm_num [Axis.length_eq, Fintype.card_sum, Coefficients.eval, scale]; omega⟩, by
    norm_num [a, b, Axis.fits, Coefficients.eval, scale]⟩

/-- The weights are a stored array. The program copies them to new slots,
one element at a time, to account explicitly for reading the input weights. -/
def grow (K W : Type) [Field K] [DecidableEq K] [Field W] [LinearOrder W] (n x y : ℕ) :
    Prog (scale K W n x y) 2 3500
      (fun I : Instance n x y K W => augment I) := by
  let r := grid K W n x y
  let L := leftAxis K W n x y
  let R := rightAxis K W n x y
  let q := arg (scale K W n x y) (Instance n x y K W)
  let a := q.leftMat.seq (matrix r.fst r.l L)
  let b := q.tl.seq (twist r.fst r.l L)
  let c := q.rightMat.seq (matrix r.snd r.r R)
  let d := q.tr.seq (twist r.snd r.r R)
  let z := arg (scale K W n x y) (Instance n x y K W × Fin n)
  let weights := (z.fst.weight.get r.pub z.snd).tab r.pub
  exact ((a.pair (b.pair (c.pair (d.pair weights)))).pack .input).fit _ _

def dropMask (w : Range m (Fin (x+1))) :
    Prog m 2 240 (fun Z : Finset (Fin (x+1)) => projectSet Z) := by
  let z := arg m ((Finset (Fin (x+1)) × Fin x) × Fin (x+1))
  let hit := ((z.snd.val.eqN z.fst.snd.val).and (z.snd.mem w z.fst.fst)).any w
  refine (hit.mask v (S := projectSet) ?_).fit _ _
  intro s i
  rw [mem_projectSet]
  constructor
  · rintro ⟨j, e, hj⟩
    have h : j = i.castSucc := Fin.ext e
    exact h ▸ hj
  · intro h
    exact ⟨i.castSucc, rfl, h⟩

def shrink (K W : Type) [Field K] [DecidableEq K] [Field W] [LinearOrder W] (n x y : ℕ) :
    Prog (scale K W n x y) 2 700 (fun p : Result n (x+1) (y+1) => clean p) := by
  let m := scale K W n x y
  let r := grid K W n x y
  let a := Range.fin m (x+1) ⟨⟨0,1,0,1⟩, by norm_num [Coefficients.eval, m, scale]⟩
  let b := Range.fin m (y+1) ⟨⟨0,0,1,1⟩, by norm_num [Coefficients.eval, m, scale]⟩
  let T := Result n (x+1) (y+1)
  let z := arg m (T × Triple (Fin n) (Fin (x+1)) (Fin (y+1)))
  let l := z.snd.snd.fst.seq (dropMask r.fst a)
  let h := z.snd.snd.snd.seq (dropMask r.snd b)
  exact ((arg m T).mapOpt (z.snd.fst.pair (l.pair h))).fit _ _

end FastLDMI.Skew.CodeGen
