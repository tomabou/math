import GMP.Near.Geo.Evolve

/-!
# Scalar construction of product addresses

The radix and the individual digits are explicit checked
computations. There is one multiplication by the radix at each
iteration of each exponentiation.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Queries.Digit GMP.Near.Micro GMP.Near.Fixed

variable {X : Type} {w p n : X → ℕ} {f : X → ℕ → ℕ}

def encodeCode (base : Code w p) (count : Code w n) (small : Poly w n)
    (value : Code (extended w) (fun z : X × ℕ × ℕ => f z.1 z.2.1)) :
    Code w (fun x => Micro.encode (p x) (f x) (n x)) := by
  let current : Code (extended w) (fun z : X × ℕ × ℕ => z.2.2) := Code.fixed _ (by fixed_formula)
  let i : Code (extended w) (fun z : X × ℕ × ℕ => z.2.1) := Code.fixed _ (by fixed_formula)
  let r := (base.left (ℕ × ℕ)).weaken (v := extended w) (fun _ => Nat.le_add_right _ _)
  exact count.indexed small (Code.number w 0) (current.add ((r.pow i (Poly.index w)).mul value))

namespace Product

abbrev Job (Y : Type) := Sorted × Block × ℕ × Y
abbrev Tick (Y : Type) := Job Y × ℕ × ℕ

variable {Y : Type}

def width (x : Tick Y) := extended weightOf x
def exponent (x : Tick Y) := height x.1.1.1.1.h x.1.2.2.1 x.2.1

def expCode : Code width (exponent (Y := Y)) := by
  let rad : Code width (fun x : Tick Y => x.1.1.1.1.h+2) := Code.fixed _ (by fixed_formula)
  let num : Code width (fun x : Tick Y => x.1.2.2.1) := Code.fixed _ (by fixed_formula)
  let ix : Code width (fun x : Tick Y => x.2.1) := Code.fixed _ (by fixed_formula)
  exact num.digit rad ix (Poly.index _)

theorem exp_small : Poly width (exponent (Y := Y)) := by
  refine ((Poly.param _).plus 2).mono (fun z => ?_)
  have e := (height_lt z.1.1.1.1.h z.1.2.2.1 z.2.1).le
  unfold exponent width extended weightOf Dim.work
  omega

def unitCode : Code width (fun z : Tick Y => 2^(exponent z)) :=
  (Code.number _ 2).pow expCode exp_small

def baseCode : Code weightOf (fun z : Job Y => base z.1.1.1.h) := by
  let r := powerCode (p := scaleOf (R := Block × ℕ × Y)) (by fixed_formula) smallDepth
  exact ((Code.number _ 2).mul r).add (Code.number _ 2)

def count : Code weightOf (fun z : Job Y => z.1.1.1.k) :=
  Code.fixed _ (by fixed_formula)

theorem count_small : Poly weightOf (fun z : Job Y => z.1.1.1.k) :=
  (Poly.param _).mono (fun _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end Product
end GMP.Near.Geo

namespace GMP.Near.Geo.Product

open GMP.Cost GMP.Queries.Digit GMP.Near.Micro GMP.Near.Fixed

variable {Y : Type} {q : Job Y → ℕ → Key}

def rank (q : Job Y → ℕ → Key) (z : Job Y) (i : ℕ) :=
  lower (z.1,z.2.1,i,q z i)

def rankCode (a : Formula Bit (fun z : Tick Y => (z.1.2.1,z.2.1,q z.1 z.2.1))) :
    Code width (fun z : Tick Y => rank q z.1 z.2.1) := by
  have pre : Move Bit (fun v : Tick Y × Question =>
      ((v.1.1.2,v.1.2),v.1.1.1,v.2)) := by certify_cost
  have post : Move Bit (fun v : ((Block × ℕ × Y) × ℕ × ℕ) × Search =>
      (((v.2.1,v.1.1),v.1.2),v.2.2)) := by certify_cost
  exact (Code.fixed width a).bind (focus lowerCode pre post (fun _ => rfl)
    (fun _ => Nat.le_add_right _ _))

def pkey (z : Job ℕ) (i : ℕ) := key (coord z.1.1 i) z.2.2.2
def qkey (z : Job (Array ℕ)) (i : ℕ) := (get z.2.2.2 i,0)

def pdigit (z : Job ℕ) (i : ℕ) := point (rank pkey z i) (height z.1.1.1.h z.2.2.1 i)
def qdigit (z : Job (Array ℕ)) (i : ℕ) := sibling (rank qkey z i) (height z.1.1.1.h z.2.2.1 i)

def pDigitCode : Code width (fun z : Tick ℕ => pdigit z.1 z.2.1) := by
  let r := rankCode (q := pkey) (by unfold pkey key coord; fixed_formula)
  exact (r.both unitCode).map (g := fun t => (2*t.1+1)/t.2) (by fixed_formula)

def qDigitCode : Code width (fun z : Tick (Array ℕ) => qdigit z.1 z.2.1) := by
  let r := rankCode (q := qkey) (by unfold qkey get; fixed_formula)
  exact (r.both unitCode).map (g := fun t => flip (2*t.1/t.2)) (by fixed_formula)

def address (z : Job ℕ) := bucket z.1.1.1.k z.1.1.1.h z.2.2.1 (rank pkey z)
def goal (z : Job (Array ℕ)) := target z.1.1.1.k z.1.1.1.h z.2.2.1 (rank qkey z)

def addressCode : Code weightOf address :=
  encodeCode (f := pdigit) baseCode count count_small pDigitCode

def goalCode : Code weightOf goal :=
  encodeCode (f := qdigit) baseCode count count_small qDigitCode

end GMP.Near.Geo.Product

/-!
# Where the product points land

Every threshold class is constant on a bucket queried by the
algorithm. Data append operations never alter the bucket of an
older point in a previously completed block.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Queries.Digit GMP.Near.Micro GMP.Near.Fixed

def location (d : Data) (u : Block) (t j : ℕ) :=
  bucket d.1.k d.1.h t (fun i => u.place (coord d i) j)

def wanted (d : Data) (u : Block) (t : ℕ) (q : Array ℕ) :=
  target d.1.k d.1.h t (fun i => u.rank (coord d i) (get q i,0))

def Same (d : Data) (q : Array ℕ) (j l : ℕ) :=
  ∀ i < d.1.k, coord d i j < get q i ↔ coord d i l < get q i

variable {d e : Data} {z : Sorted} {u : Block} {n t j l : ℕ} {q : Array ℕ}

theorem Product.address_eq (lu : Listed z u) (low : u.1 ≤ z.1.1.h) :
    Product.address (z,u,t,j) = location z.1 u t j := by
  apply Micro.encode_eq
  intro i hi
  have b : Product.rank Product.pkey (z,u,t,j) i = u.place (coord z.1 i) j :=
    lower_eq lu low hi _
  exact congrArg (fun v => point v (height z.1.1.h t i)) b

theorem Product.goal_eq (lu : Listed z u) (low : u.1 ≤ z.1.1.h) :
    Product.goal (z,u,t,q) = wanted z.1 u t q := by
  apply Micro.encode_eq
  intro i hi
  have b : Product.rank Product.qkey (z,u,t,q) i = u.rank (coord z.1 i) (get q i,0) :=
    lower_eq lu low hi _
  exact congrArg (fun v => sibling v (height z.1.1.h t i)) b

theorem Prior.location_eq (a : Prior d e) (c : Block.complete d.1.h (size d) u)
    (hj : u.member j) :
    location e u t j = location d u t j := by
  unfold location
  rw [a.same]
  apply Micro.encode_eq
  intro i hi
  exact congrArg (fun v => point v (height d.1.h t i)) (a.place c hi hj)

theorem place_small (cu : Block.complete d.1.h n u) (hj : u.member j) :
    ∀ i < d.1.k, u.place (coord d i) j < 2^d.1.h :=
  fun _ _ => (Block.place_lt _ hj).trans_le (Nat.pow_le_pow_right (by decide) cu.1)

theorem rank_small (cu : Block.complete d.1.h n u) :
    ∀ i < d.1.k, u.rank (coord d i) (get q i,0) ≤ 2^d.1.h :=
  fun _ _ => (Block.rank_le _ _ _).trans (Nat.pow_le_pow_right (by decide) cu.1)

theorem location_lt (g : Good d) (cu : Block.complete d.1.h n u) (hj : u.member j) :
    location d u t j < d.1.width :=
  (bucket_lt t (place_small (d := d) cu hj)).trans_eq g.columns.symm

theorem wanted_lt (g : Good d) (cu : Block.complete d.1.h n u) :
    wanted d u t q < d.1.width :=
  (target_lt t (rank_small (q := q) (d := d) cu)).trans_eq g.columns.symm

theorem location_cover (g : Good d) (cu : Block.complete d.1.h n u) (hj : u.member j) :
    ∃ t < d.1.lists, location d u t j = wanted d u t q := by
  rw [g.count]
  exact box_cover (place_small (d := d) cu hj) (rank_small (q := q) (d := d) cu)

theorem location_same (cu : Block.complete d.1.h n u) (hj : u.member j) (hl : u.member l)
    (ej : location d u t j = wanted d u t q) (el : location d u t l = wanted d u t q) :
    Same d q j l := by
  intro i hi
  rw [← Block.strict_iff hj,← Block.strict_iff hl]
  exact uniform (place_small (d := d) cu hj) (place_small (d := d) cu hl) (rank_small (q := q) (d := d) cu) ej el i hi

end GMP.Near.Geo
