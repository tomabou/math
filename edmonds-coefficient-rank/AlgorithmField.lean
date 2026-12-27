import AlgorithmGrid
import SCBackend

/-!
# From arbitrary input fields to programs using only that field

This file constructs the coefficient buffers for the entire input and
the auxiliary grid. The second part of the code operates on those buffers
by compilation with Scalar.backend. Neither the answer nor the grid size
requires a test of the characteristic or of the cardinality of the field.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.Algorithm
open Scalar Carrier

variable {K : Type} [Field K] {r c n d g H : ℕ}

def changeField (p : Input r c n K) : Input r c n (Aux K) :=
  (p.1.map (constants K), fun i => (p.2 i).map (constants K))

theorem change_valid {p : Input r c n K} (h : Valid d p) : Valid d (changeField p) := by
  intro i
  change ((p.2 i).map (constants K)).rank ≤ d
  rw [rank_map]
  exact h i

theorem change_target (p : Input r c n K) : target (changeField p) = target p :=
  comm_pencil _ _ (constants K)

theorem change_bound (p : Input r c n K) : InputBound 0 (changeField p) := by
  constructor
  · intro i j
    exact (ht_constants _).le
  · intro i a b
    exact (ht_constants _).le

def encodeMat (H : ℕ) (M : Mat r c K) : Mat r c (Fraction K H) := M.map (opConst H)

def buffers (H g : ℕ) (p : Input r c n K) : Instance r c n g (Fraction K H) :=
  ((encodeMat H p.1,fun i => encodeMat H (p.2 i)),fun j => opPower K H j.val)

def encodingCost (r c H : ℕ) := (r*c+1)*(9+simCost H+1+3+2)

def bufferCost (r c n g H : ℕ) :=
  let m := encodingCost r c H
  let a := 2+m+1
  let b := (n+1)*(6+m+1+1+2)
  let grid := (g+1)*(3+simCost H+1+1+2)
  a+b+1+grid+1

def certEncodeMat (K : Type) [Field K] (r c H : ℕ) :
    Total K (fun M : Mat r c K => encodeMat H M) (encodingCost r c H) := by
  letI : Height K := trivialHeight K
  let x := Total.arg K (Mat r c K × Fin r × Fin c)
  let entry := Total.feed (x.fst.getM x.snd.fst x.snd.snd) (certConst K H)
  let a := Cert.mat (P := fun _ => True) (f := fun M : Mat r c K => encodeMat H M) entry
  exact a.weaken (by simp only [Fintype.card_fin, Index.width_prod, Index.width_fin, encodingCost]; exact le_rfl)

def certBuffers (K : Type) [Field K] (r c n g H : ℕ) :
    Total K (fun p : Input r c n K => buffers H g p) (bufferCost r c n g H) := by
  letI : Height K := trivialHeight K
  let x := Total.arg K (Input r c n K)
  let y := Total.arg K (Input r c n K × Fin n)
  let z := Total.arg K (Input r c n K × Fin g)
  let m := certEncodeMat K r c H
  let a := Total.feed x.fst m
  let b := Cert.tab (P := fun _ => True) (f := fun p : Input r c n K =>
    fun i => encodeMat H (p.2 i)) (Total.feed (y.fst.snd.read y.snd) m)
  let grid := Cert.tab (P := fun _ => True) (f := fun _ : Input r c n K =>
    fun i : Fin g => opPower K H i.val) (Total.feed z.snd.val (certPower K H))
  exact ((a.pair b).pair grid).weaken (by simp only [Fintype.card_fin, Index.width_fin, bufferCost]; exact le_rfl)

theorem buffers_ok (p : Input r c n K) (hg : g ≤ H) :
    letI : Height K := trivialHeight K
    ((native (certBuffers K r c n g H)).run p).Good
      (rel (F := Aux K) (R := Fraction K H) (X := Instance r c n g (Aux K)) (Rep (K := K) (H := H)) (changeField p,powers K g))
      (bufferCost r c n g H) (bufferCost r c n g H) := by
  letI : Height K := trivialHeight K
  refine native_good (certBuffers K r c n g H) (x := p)
    ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩ ?_
  intro v e
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j
    exact frac_eq (e.1.1 i j) ▸ rep_const H (p.1 i j)
  · intro k i j
    exact frac_eq (e.1.2 k i j) ▸ rep_const H (p.2 k i j)
  · intro i
    exact frac_eq (e.2 i) ▸ rep_power K (i.isLt.le.trans hg)

/-- b is the simultaneous capacity and step bound for the abstract
calculation. All grid positions fit within b+g. -/
def auxBudget (s : Budget d) (L r c n g : ℕ) := answerCost s L r c n g 0 g

def costOverField (s : Budget d) (L r c n : ℕ) :=
  let g := gridSize s n
  let b := auxBudget s L r c n g
  bufferCost r c n g (b+g) + b*simCost (b+g)

/-- A closed program. Its only scalar type is K, even when K is finite. -/
def fieldProgram (s : Budget d) (L : ℕ) (K : Type) [Field K] (r c n : ℕ) :
    Code K (Input r c n K) ℕ := by
  letI : Height K := trivialHeight K
  let g := gridSize s n
  let b := auxBudget s L r c n g
  let prepare := native (certBuffers K r c n g (b+g))
  let search := (certAnswer (F := Aux K) (r := r) (c := c) (n := n) (g := g) s L 0 g).lower
    (backend K (b+g))
  exact .seq prepare search.code

/-- Arithmetic execution over K. -/
def runField {X Y : Type} (p : Code K X Y) (x : X) : Outcome Y :=
  letI : Height K := trivialHeight K
  p.run x

theorem seq_record {X Y : Type} [Height K]
    (a : Code K X Y) (b : Code K Y ℕ) (x : X) (t v w : ℕ)
    (u : (a.run x).steps ≤ v)
    (q : t = (b.run (a.run x).value).value)
    (z : (b.run (a.run x).value).steps ≤ w) :
    let o := (a.seq b).run x
    o.value = t ∧ o.steps ≤ v+w := by
  rw [Code.run]
  exact ⟨q.symm,Nat.add_le_add u z⟩

theorem runField_spec (s : Budget d) (L : ℕ) (p : Input r c n K) :
    let z := runField (fieldProgram s L K r c n) p
    z.value = answer s L (changeField p) (powers K (gridSize s n)) ∧
      z.steps ≤ costOverField s L r c n := by
  letI : Height K := trivialHeight K
  let g := gridSize s n
  let b := auxBudget s L r c n g
  let A := backend K (b+g)
  let a := native (certBuffers K r c n g (b+g))
  have t := buffers_ok p (Nat.le_add_left g b)
  let u := (certAnswer (F := Aux K) (r := r) (c := c) (n := n) (g := g) s L 0 g).lower A
  have h := u.spec (show b ≤ b+g from Nat.le_add_right _ _) (changeField p,powers K g)
    ⟨change_bound p,powers_bound K g⟩ (a.run p).value t.ok
  exact seq_record a u.code p (answer s L (changeField p) (powers K g))
    (bufferCost r c n g (b+g)) (b*simCost (b+g)) t.time h.ok h.time

theorem runField_correct {s : Budget d} {L : ℕ} (cover : Covers s 1 L)
    {p : Input r c n K} (valid : Valid d p) :
    (runField (fieldProgram s L K r c n) p).value = target p := by
  letI := infiniteAux K
  exact (runField_spec s L p).1.trans
    ((answer_correct cover (grid_big (powers_injective K _)) (change_valid valid)).trans
      (change_target p))

section Polynomial
variable {Y : Type} {size R C N G B : Y → ℕ}

theorem poly_bufferCost (hr : PBound size R) (hc : PBound size C) (hn : PBound size N)
    (hg : PBound size G) (hh : PBound size B) :
    PBound size (fun y => bufferCost (R y) (C y) (N y) (G y) (B y)) := by
  let pc := fun m => PBound.const (s := size) m
  have work := simCost_poly hh
  have mat := ((hr.mul hc).add (pc 1)).mul
    (((((pc 9).add work).add (pc 1)).add (pc 3)).add (pc 2))
  have a := ((pc 2).add mat).add (pc 1)
  have b := (hn.add (pc 1)).mul (((((pc 6).add mat).add (pc 1)).add (pc 1)).add (pc 2))
  have grid := (hg.add (pc 1)).mul (((((pc 3).add work).add (pc 1)).add (pc 1)).add (pc 2))
  exact ((((a.add b).add (pc 1)).add grid).add (pc 1))

theorem poly_costOverField (s : Budget d) (L : ℕ)
    (hr : PBound size R) (hc : PBound size C) (hn : PBound size N) :
    PBound size (fun y => costOverField s L (R y) (C y) (N y)) := by
  have hg := poly_gridSize s hn
  have b := poly_answerCost s L hr hc hn hg (.const 0) hg
  exact (poly_bufferCost hr hc hn hg (b.add hg)).add (b.mul (simCost_poly (b.add hg)))

end Polynomial
end BoundedRank.Algorithm
