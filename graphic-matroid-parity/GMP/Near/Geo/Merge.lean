import GMP.Near.Geo.Lift
import GMP.Near.Geo.Rank
import GMP.Near.Micro.Lookup

/-!
# Storage layout for a single geometric dictionary

A tag holds two identifiers and two endpoints. Each inserted point
stores a separate scalar for each coordinate. Rank directories use
one sparse word per coordinate, height and slot.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro

abbrev Dim := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Tag := ℕ × ℕ × ℕ × ℕ
abbrev Data := Dim × Array ℕ × Array Tag
abbrev Sorted := Data × Sparse

namespace Dim

def k (d : Dim) := d.1
def h (d : Dim) := d.2.1
def space (d : Dim) := d.2.2.1
def lists (d : Dim) := d.2.2.2.1
def width (d : Dim) := d.2.2.2.2
def work (d : Dim) := k d+h d+lists d

def plan (k h : ℕ) : Dim := (k,h,2^h,levels k h,boxes k h)

structure Exact (d : Dim) : Prop where
  limit : space d = 2^h d
  count : lists d = levels (k d) (h d)
  columns : width d = boxes (k d) (h d)

theorem canonical (k h : ℕ) : Exact (plan k h) := ⟨rfl,rfl,rfl⟩

def slots (d : Dim) := (h d + 1)*k d*space d
def index (d : Dim) (j i r : ℕ) := (j*k d+i)*space d+r

variable {d : Dim} {i r j a b c : ℕ}

theorem index_lt (hj : j ≤ h d) (hi : i < k d) (hr : r < space d) :
    index d j i r < slots d :=
  Guide.code_lt hr (Guide.code_lt hi (Nat.lt_succ_of_le hj))

theorem index_eq (hi : i < k d) (hr : r < space d) (hb : b < k d) (hc : c < space d) :
    index d j i r = index d a b c ↔ j = a ∧ i = b ∧ r = c := by
  constructor
  · intro eq
    unfold index at eq
    have top := congrArg (· / space d) eq
    have bot := congrArg (· % space d) eq
    simp only [Guide.code_div _ hr,Guide.code_div _ hc] at top
    simp only [Guide.code_mod _ hr,Guide.code_mod _ hc] at bot
    have x := congrArg (· / k d) top
    have y := congrArg (· % k d) top
    simp only [Guide.code_div _ hi,Guide.code_div _ hb] at x
    simp only [Guide.code_mod _ hi,Guide.code_mod _ hb] at y
    exact ⟨x,y,bot⟩
  rintro ⟨rfl,rfl,rfl⟩
  rfl

end Dim

def size (d : Data) := d.2.2.size
def tag (d : Data) (j : ℕ) := d.2.2[j]?.getD (0,0,0,0)
def coord (d : Data) (i j : ℕ) := d.2.1[j*d.1.k+i]?.getD 0

structure Good (d : Data) : Prop extends Dim.Exact d.1 where
  room : size d ≤ d.1.space
  length : d.2.1.size = size d*d.1.k

def perm (z : Sorted) (u : Block) (i x : ℕ) :=
  read (z.2,z.1.1.index u.1 i (u.slot x))

def Listed (z : Sorted) (u : Block) :=
  ∀ i < z.1.1.k, ∀ j, u.member j → perm z u i (u.place (coord z.1 i) j) = j

structure Indexed (z : Sorted) (s : ℕ) : Prop extends Good z.1 where
  capacity : z.2.size = z.1.1.slots
  complete : ∀ u, Block.complete z.1.1.h s u → Listed z u
  le : s ≤ size z.1

end GMP.Near.Geo

/-!
# Lower bound within a sorted coordinate

A scalar probe reads one entry of the permutation and then the
corresponding coordinate. The extra scalar passed to the probe
is the length of the block, computed once before the search.
-/

namespace GMP.Near.Geo

open GMP.Queries.Digit GMP.Near.Micro GMP.Near.Fixed

abbrev Search := Sorted × Block × ℕ × Key

def depth (x : Search) :=
  if x.2.1.1 ≤ x.1.1.1.h then x.2.1.1 else x.1.1.1.h

def test (v : (Search × ℕ) × ℕ) :=
  let x := v.1.1
  let n := v.1.2
  let j := v.2
  let a := x.1.1.1.index x.2.1.1 x.2.2.1 (x.2.1.2*n+(j-1))
  let r := read (x.1.2,a)
  if j = 0 then true else if n < j then false else
    less (key (coord x.1.1 x.2.2.1) r) x.2.2.2

def lower (x : Search) :=
  Geo.lift (depth x+1) (fun j => test ((x,2^depth x),j))

def weight (x : Search) := x.1.1.1.work

theorem depth_le (x : Search) : depth x ≤ weight x := by
  unfold depth weight Dim.work
  split <;> omega

def depthFormula : Formula Bit depth := by fixed_formula

def testFormula : Formula Bit test := by
  unfold test
  fixed_formula [readFormula]

def lowerCode : Code weight lower := by
  have size : Poly weight depth := (Poly.param _).mono depth_le
  let len := (Code.number weight 2).pow (Code.fixed _ depthFormula) size
  let add : Formula Bit (fun z : Search × ℕ => depth z.1+1) :=
    by fixed_formula [depthFormula]
  exact len.bind (liftCode add ((size.change Prod.fst (fun _ => le_rfl)).plus 1) testFormula)

variable {z : Sorted} {u : Block} {i : ℕ} {a : Key}

theorem test_eq (listed : Listed z u) (hi : i < z.1.1.k) (a : Key) (j : ℕ) :
    test (((z,u,i,a),u.length),j) = true ↔ j ≤ u.rank (coord z.1 i) a := by
  have len := Block.rank_le u (coord z.1 i) a
  change (if j = 0 then true else if u.length < j then false else
    less (key (coord z.1 i) (perm z u i (j-1))) a) = true ↔ _
  by_cases zero : j = 0
  · simp [zero]
  rw [ite_eq_right zero]
  rcases Nat.lt_or_ge u.length j with lt|le
  · rw [ite_eq_left lt]
    simp only [Bool.false_eq_true,false_iff]
    omega
  rw [ite_eq_right le.not_gt]
  obtain ⟨r,m,eq⟩ := Block.filled (coord z.1 i) (show j-1 < u.length by omega)
  rw [← eq,listed i hi r m,← Block.before m,eq]
  omega

theorem lower_eq (listed : Listed z u) (hu : u.1 ≤ z.1.1.h) (hi : i < z.1.1.k)
    (a : Key) : lower (z,u,i,a) = u.rank (coord z.1 i) a := by
  have eq : depth (z,u,i,a) = u.1 := ite_eq_left hu
  rw [lower,eq]
  apply lift_eq _ (test_eq listed hi a)
  have := Block.rank_le u (coord z.1 i) a
  rw [pow_succ]
  unfold Block.length at this
  have pos := two_pos u.1
  omega

end GMP.Near.Geo

/-!
# Sharing an immutable environment among several searches

Linear rearrangements expose the data and permutation arrays.
Each search returns the same arrays to the caller.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Queries.Digit GMP.Near.Micro GMP.Near.Fixed

variable {X Y T R : Type} {w : X → ℕ} {f : X → Y}
    {v : R → T × X} {r : T × X → R} {u : R → ℕ}

def focus (p : Code w f) (a : Move Bit v) (b : Move Bit r)
    (eq : ∀ x, r (v x) = x) (le : ∀ x, w (v x).2 ≤ u x) :
    Code u (fun x => f (v x).2) where
  run x := p.run (v x).2
  checked := checkedFocus a b eq p.checked
  value _ := p.value _
  time := p.time.change (fun x => (v x).2) le

abbrev Question := Block × ℕ × Key

def weightOf (x : Sorted × R) := x.1.1.1.work

def searchCode {arg : Sorted × R → Question} (q : Code weightOf arg) :
    Code weightOf (fun x => lower (x.1,arg x)) := by
  have pre : Move Bit (fun z : (Sorted × R) × Question => (z.1.2,z.1.1,z.2)) :=
    (by certify_cost)
  have post : Move Bit (fun z : R × Search => ((z.2.1,z.1),z.2.2)) :=
    (by certify_cost)
  exact q.bind (focus lowerCode pre post (fun _ => rfl) (fun _ => le_rfl))

def scaleOf (x : Sorted × R) := x.1.1.1.h

def powerCode {p : X → ℕ} (a : Formula Bit p) (b : Poly w p) :
    Code w (fun x => 2^p x) := (Code.number w 2).pow (Code.fixed _ a) b

theorem smallDepth : Poly (weightOf (R := R)) scaleOf := by
  exact (Poly.param _).mono (fun z =>
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

def heightOf {p : Sorted × R → ℕ} (a : Formula Bit p)
    (le : ∀ z, p z ≤ scaleOf z) : Code weightOf (fun x => 2^p x) :=
  powerCode a (smallDepth.mono le)

end GMP.Near.Geo

/-!
# Conditional execution with a uniform polynomial bound
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Queries.Digit GMP.Near.Micro GMP.Near.Fixed GMP.Reduction.ArrayCode

variable {X Y S : Type} {w : X → ℕ} {f g : X → Y} {b : X → Bool}

private theorem branch_le (a : Run Bool) (p q : Run Y) :
    (Cost.branch a (fun _ => p) (fun _ => q)).2 ≤ a.2+p.2+q.2+1 := by
  unfold Cost.branch
  split <;> dsimp only <;> omega

def either (test : Formula Bit b) (yes : Code w f) (no : Code w g) :
    Code w (fun x => if b x then f x else g x) where
  run x := Cost.branch (test.run x) (fun _ => yes.run x) (fun _ => no.run x)
  checked := branchKeep test.check yes.checked no.checked
  value x := by
    simp only [Cost.branch,test.value]
    split <;> first | exact yes.value x | exact no.value x
  time := by
    obtain ⟨k,h⟩ := test.bounded
    have p := (Poly.const w k).mono (u := fun x => (test.run x).2) h
    exact (((p.add yes.time).add no.time).plus 1).mono (fun _ => branch_le ..)

def Edit.skip (w : X → ℕ) (S : Type) : Edit w (fun z : X × S => z.2) :=
  ⟨fun z => ret z.2,.value .arg,fun _ => rfl,Poly.const _ 0⟩

variable {a : X × S → Bool} {m n : X × S → S}

def Edit.either (test : Formula Bit a) (yes : Edit w m) (no : Edit w n) :
    Edit w (fun x => if a x then m x else n x) where
  run x := Cost.branch (test.run x) (fun _ => yes.run x) (fun _ => no.run x)
  checked := branchKeep test.check yes.checked no.checked
  value x := by
    simp only [Cost.branch,test.value]
    split <;> first | exact yes.value x | exact no.value x
  time := by
    obtain ⟨k,h⟩ := test.bounded
    have p := (Poly.const (fun z : X × S => w z.1) k).mono (u := fun x => (test.run x).2) h
    exact (((p.add yes.time).add no.time).plus 1).mono (fun _ => branch_le ..)

end GMP.Near.Geo

/-!
# Constructing a sorted block in one pass over its points

Every entry finds its rank in each child separately and adds
the two ranks. The permutation slot is therefore known before
writing. The children remain available for later insertions.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Queries.Digit GMP.Near.Micro GMP.Near.Fixed

def Block.child (b : Bool) (u : Block) := if b then right u else left u

abbrev Layer := Block × ℕ × ℕ
abbrev Seek := Sorted × Layer

def heightCap (v : Seek) :=
  if v.2.1.1 ≤ v.1.1.1.h then v.2.1.1 else v.1.1.1.h

def length (v : Seek) := 2^heightCap v

def original (v : Seek) := v.2.1.2 * length v + v.2.2.1

def request (b : Bool) (v : Seek × ℕ) : Question :=
  (v.1.2.1.child b,v.1.2.2.2,key (coord v.1.1.1 v.1.2.2.2) v.2)

def part (b : Bool) (v : Seek) := lower (v.1,request b (v,original v))

def merge (v : Seek) :=
  if decide (v.2.1.1 = 0) then 0 else part false v + part true v

def slot (v : Seek × ℕ × ℕ) :=
  let u := v.1.2.1
  let off := u.2*v.2.1
  (v.1.1.1.1.index u.1 v.1.2.2.2 (off+v.2.2),off+v.1.2.2.1)

def entry (v : Seek) := slot (v,length v,merge v)

def lengthCode : Code weightOf length :=
  heightOf (p := heightCap) (by fixed_formula) (by
    intro z
    unfold heightCap scaleOf
    split <;> omega)

def originalCode : Code weightOf original :=
  lengthCode.after (g := fun z => z.1.2.1.2*z.2+z.1.2.2.1) (by fixed_formula)

def partCode (b : Bool) : Code weightOf (part b) :=
  searchCode (originalCode.after (g := request b) (by fixed_formula))

def mergeCode : Code weightOf merge :=
  either (b := fun v : Seek => decide (v.2.1.1 = 0)) (by fixed_formula)
    (Code.number _ 0) ((partCode false).add (partCode true))

def entryCode : Code weightOf entry :=
  (lengthCode.both mergeCode).after (g := slot) (by fixed_formula)

variable {z : Sorted} {u : Block} {i t H n j : ℕ}

theorem length_eq (hu : u.1 ≤ z.1.1.h) (i t) :
    length (z,u,i,t) = u.length := by
  simp only [length,heightCap,hu,ite_true,Block.length]

theorem original_eq (hu : u.1 ≤ z.1.1.h) (i t) :
    original (z,u,i,t) = u.slot i := by
  rw [original,length_eq hu]
  rfl

theorem part_eq (b : Bool) (hu : u.1 ≤ z.1.1.h) (ht : t < z.1.1.k)
    (a : Listed z (u.child b)) (i : ℕ) :
    part b (z,u,i,t) =
      (u.child b).rank (coord z.1 t) (key (coord z.1 t) (u.slot i)) := by
  have low : (u.child b).1 ≤ z.1.1.h := by
    unfold Block.child
    split <;> exact (Nat.sub_le ..).trans hu
  rw [part,original_eq hu]
  exact lower_eq a low ht _

theorem merge_eq (hu : u.1 ≤ z.1.1.h) (ht : t < z.1.1.k) (hi : i < u.length)
    (a : 0 < u.1 → Listed z u.left ∧ Listed z u.right) :
    merge (z,u,i,t) = u.place (coord z.1 t) (u.slot i) := by
  by_cases zero : u.1 = 0
  · rw [Block.singleton zero _ (Block.slot_mem hi)]
    simp only [merge,zero,decide_true,ite_true]
  have pos := Nat.pos_of_ne_zero zero
  simp only [merge,zero,decide_false,Bool.false_eq_true,ite_false]
  rw [part_eq false hu ht (a pos).1,part_eq true hu ht (a pos).2]
  exact (Block.parent pos _ _).symm

theorem entry_eq (hu : u.1 ≤ z.1.1.h) (ht : t < z.1.1.k) (hi : i < u.length)
    (a : 0 < u.1 → Listed z u.left ∧ Listed z u.right) :
    entry (z,u,i,t) =
      (z.1.1.index u.1 t (u.slot (u.place (coord z.1 t) (u.slot i))),u.slot i) := by
  rw [entry,length_eq hu,merge_eq hu ht hi a]
  rfl

end GMP.Near.Geo
