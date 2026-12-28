import GMP.Near.Color.Service
import GMP.Near.Short.Coordinates

/-!
# Fixed four-tuples and their scalar indices
-/

namespace GMP.Near.Cell

open GMP.Near.Bins GMP.Near.Micro

abbrev Four (α : Type) := α × α × α × α

variable {α β : Type}

def allFour (f : ℕ → α) : Four α := (f 0,f 1,f 2,f 3)
def each (f : α → β) (v : Four α) : Four β := (f v.1,f v.2.1,f v.2.2.1,f v.2.2.2)

theorem at_four (f : ℕ → α) {i : ℕ} (hi : i < 4) :
    axis (allFour f) i = f i := by
  interval_cases i <;> rfl

theorem at_each (f : α → β) (v : Four α) (i : ℕ) :
    axis (each f v) i = f (axis v i) := by
  unfold each axis
  split_ifs <;> rfl

theorem four_ext {x y : Four α} (h : ∀ i < 4, axis x i = axis y i) : x = y :=
  Prod.ext (h 0 (by decide))
    (Prod.ext (h 1 (by decide)) (Prod.ext (h 2 (by decide)) (h 3 (by decide))))

def fourth (a : ℕ) := a*a*a*a

theorem fourth_eq (a : ℕ) : fourth a = a^4 := by simp [fourth,pow_succ]

def code (a : ℕ) (x : Four ℕ) := ((x.2.2.2*a+x.2.2.1)*a+x.2.1)*a+x.1

def parts (a i : ℕ) : Four ℕ := (i%a,i/a%a,i/a/a%a,i/a/a/a%a)

def Small (a : ℕ) (x : Four ℕ) := ∀ i < 4, axis x i < a

variable {a i : ℕ} {x : Four ℕ}

theorem code_lt (h : Small a x) : code a x < fourth a :=
  Guide.code_lt (h 0 (by decide)) (Guide.code_lt (h 1 (by decide))
    (Guide.code_lt (h 2 (by decide)) (h 3 (by decide))))

theorem parts_small (pos : 0 < a) (i : ℕ) : Small a (parts a i) := by
  intro j hj
  interval_cases j <;> exact Nat.mod_lt _ pos

theorem parts_code (h : Small a x) : parts a (code a x) = x := by
  have x0 : x.1 < a := h 0 (by decide)
  have x1 : x.2.1 < a := h 1 (by decide)
  have x2 : x.2.2.1 < a := h 2 (by decide)
  have x3 : x.2.2.2 < a := h 3 (by decide)
  simp only [parts,code,Guide.code_mod _ x0,Guide.code_div _ x0,Guide.code_mod _ x1,
    Guide.code_div _ x1,Guide.code_mod _ x2,Guide.code_div _ x2,Nat.mod_eq_of_lt x3]

theorem code_parts (pos : 0 < a) (hi : i < fourth a) : code a (parts a i) = i := by
  have lt : i/a/a/a < a := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.div_lt_iff_lt_mul pos,Nat.div_lt_iff_lt_mul pos]
    exact hi
  simp only [code,parts,Nat.mod_eq_of_lt lt,Nat.mul_comm _ a,Nat.div_add_mod]

end GMP.Near.Cell

/-!
# One complete dyadic axis
-/

namespace GMP.Near.Cell

open GMP.Near.Geo GMP.Near.Micro

abbrev Shape := ℕ × ℕ

def plan (h : ℕ) : Shape := (h,2^h)
def Exact (v : Shape) := v.2 = 2^v.1
def stride (v : Shape) := v.1+1
def axisSize (v : Shape) := stride v*v.2
def root (v : Shape) : Block := (v.1,0)
def above (i h : ℕ) : Block := (h,i/2^h)
def Full (v : Shape) (u : Block) := Block.complete v.1 v.2 u

def address (v : Shape) (u : Block) := u.1*v.2+u.2
def decode (v : Shape) (i : ℕ) : Block := (i/v.2,i%v.2)

variable {v : Shape} {u t : Block} {i j h k : ℕ}

theorem Exact.pos (a : Exact v) : 0 < v.2 := a.symm ▸ two_pos _

theorem Exact.top (a : Exact v) : Full v (root v) := by
  refine Block.complete_iff.mpr ⟨le_rfl,?_⟩
  change 1*2^v.1 ≤ v.2
  rw [one_mul]
  exact a.ge

theorem Exact.inside (a : Exact v) (hi : i < v.2) : (root v).member i := by
  rw [Block.locate]
  exact Nat.div_eq_of_lt (hi.trans_eq a)

theorem above_mem (i h : ℕ) : (above i h).member i := Block.locate.mpr rfl

theorem above_eq (inside : u.member i) : above i u.1 = u :=
  Prod.ext rfl (Block.locate.mp inside)

theorem Exact.above (a : Exact v) (hi : i < v.2) (hh : h ≤ v.1) :
    Full v (above i h) := by
  refine ⟨hh,?_⟩
  have size : v.2 = 2^(v.1-h)*2^h := by rw [← Nat.pow_add,Nat.sub_add_cancel hh]; exact a
  change i/2^h < v.2/2^h
  rw [size,Nat.mul_div_cancel _ (two_pos _),Nat.div_lt_iff_lt_mul (two_pos _)]
  exact hi.trans_eq size

theorem Full.index (x : Full v u) : u.2 < v.2 :=
  x.2.trans_le (Nat.div_le_self _ _)

theorem Full.small (x : Full v u) : address v u < axisSize v :=
  Guide.code_lt x.index (Nat.lt_succ_of_le x.1)

theorem Full.recover (x : Full v u) : decode v (address v u) = u :=
  Prod.ext (Guide.code_div _ x.index) (Guide.code_mod _ x.index)

theorem Full.children (x : Full v u) (pos : 0 < u.1) : Full v u.left ∧ Full v u.right := by
  obtain ⟨a,b⟩ := Block.children (n := v.2) (j := 0) (Or.inl x) pos
  exact ⟨Block.built_first.mp a,Block.built_first.mp b⟩

theorem left_height (u : Block) : u.left.1 = u.1-1 := rfl
theorem right_height (u : Block) : u.right.1 = u.1-1 := rfl

theorem member_child (h : u.member i) (p : 0 < u.1) :
    above i (u.1-1) = u.left ∨ above i (u.1-1) = u.right := by
  rcases (Block.union p _).mp h with l|r
  · exact Or.inl (above_eq l)
  exact Or.inr (above_eq r)

theorem at_bottom (h : u.1 = 0) : u.member i ↔ i = u.2 := by
  rw [Block.locate,h,pow_zero,Nat.div_one]

end GMP.Near.Cell

/-!
# Static products of four dyadic axes

For each such product the last axis forms a separate segment
tree indexed by the original position in the local list.
-/

namespace GMP.Near.Cell

open GMP.Near.Geo GMP.Near.Micro GMP.Near.Bins

abbrev Box := Four Block
abbrev Node := Box × Block

def productSize (v : Shape) := fourth (axisSize v)
def count (v : Shape) := productSize v*axisSize v
def boxes (v : Shape) := fourth (stride v)
def changes (v : Shape) := boxes v*stride v

def number (v : Shape) (b : Box) := code (axisSize v) (each (address v) b)
def productAt (v : Shape) (n : ℕ) := each (decode v) (parts (axisSize v) n)

def key (v : Shape) (z : Node) := number v z.1*axisSize v+address v z.2
def atNode (v : Shape) (n : ℕ) : Node :=
  (productAt v (n / axisSize v),decode v (n % axisSize v))

def Valid (v : Shape) (b : Box) := ∀ i < 4, Full v (axis b i)
def Legal (v : Shape) (z : Node) := Valid v z.1 ∧ Full v z.2

def rank (r : Radix.Key) (b : Box) := ∀ i < 4, (axis b i).member (axis r i)

def heights (b : Box) := each Prod.fst b
def serial (v : Shape) (b : Box) := code (stride v) (heights b)

def visit (v : Shape) (r : Radix.Key) (i : ℕ) : Box :=
  let l := parts (stride v) i
  allFour (fun j => above (axis r j) (axis l j))

variable {v : Shape} {b c : Box} {u w : Node} {r : Radix.Key} {i j : ℕ}

theorem Valid.address (h : Valid v b) : Small (axisSize v) (each (Cell.address v) b) := by
  intro j hj
  rw [at_each]
  exact (h _ hj).small

theorem Valid.small (h : Valid v b) : number v b < productSize v := code_lt h.address

theorem Valid.recover (h : Valid v b) : productAt v (number v b) = b := by
  rw [productAt,number,parts_code h.address]
  apply four_ext
  intro i hi
  rw [at_each,at_each]
  exact (h _ hi).recover

theorem Valid.low (h : Valid v b) : Small (stride v) (heights b) := by
  intro j hj
  rw [heights,at_each]
  exact Nat.lt_succ_of_le (h _ hj).1

theorem Valid.serial_lt (h : Valid v b) : serial v b < boxes v := code_lt h.low

theorem Legal.small (h : Legal v u) : key v u < count v :=
  Guide.code_lt h.2.small h.1.small

theorem Legal.recover (h : Legal v u) : atNode v (key v u) = u := by
  rw [atNode,key,Guide.code_mod _ h.2.small,Guide.code_div _ h.2.small,h.2.recover,h.1.recover]

theorem Legal.eq (a : Legal v u) (b : Legal v w) (h : key v u = key v w) : u = w :=
  a.recover.symm.trans ((congrArg (atNode v) h).trans b.recover)

theorem visit_at (v : Shape) (r : Radix.Key) (i : ℕ) (hj : j < 4) :
    axis (visit v r i) j = above (axis r j) (axis (parts (stride v) i) j) :=
  at_four _ hj

theorem visit_valid (a : Exact v) (small : Small v.2 r) (i : ℕ) :
    Valid v (visit v r i) := by
  intro j hj
  rw [visit_at v r i hj]
  exact a.above (small _ hj) (Nat.le_of_lt_succ (parts_small (Nat.succ_pos _) i _ hj))

theorem visit_inside (v : Shape) (r : Radix.Key) (i : ℕ) : rank r (visit v r i) := by
  intro j hj
  rw [visit_at v r i hj]
  exact above_mem _ _

theorem visit_serial (v : Shape) (r : Radix.Key) (hi : i < boxes v) :
    serial v (visit v r i) = i := by
  have eq : heights (visit v r i) = parts (stride v) i := by
    apply four_ext
    intro j hj
    rw [heights,at_each,visit_at v r i hj]
    rfl
  rw [serial,eq,code_parts (a := stride v) (Nat.succ_pos _) hi]

theorem visit_recover (h : Valid v b) (inside : rank r b) : visit v r (serial v b) = b := by
  apply four_ext
  intro j hj
  rw [visit_at _ _ _ hj,serial,parts_code h.low,heights,at_each]
  exact above_eq (inside j hj)

end GMP.Near.Cell

/-!
# Processing the ancestors of one position

Within each of the four-dimensional products, a fifth-axis child
precedes its parent. Nothing depends on a fifth-axis tree order
between different products.
-/

namespace GMP.Near.Cell

open GMP.Near.Micro GMP.Near.Geo

def covers (r : Radix.Key) (i : ℕ) (u : Node) := rank r u.1 ∧ u.2.member i

def path (v : Shape) (r : Radix.Key) (i j : ℕ) : Node :=
  (visit v r (j / stride v),above i (j % stride v))

def step (v : Shape) (u : Node) := serial v u.1*stride v+u.2.1

def left (u : Node) : Node := (u.1,u.2.left)
def right (u : Node) : Node := (u.1,u.2.right)

variable {v : Shape} {r : Radix.Key} {i j : ℕ} {u : Node}

theorem path_legal (a : Exact v) (small : Small v.2 r) (hi : i < v.2) (j : ℕ) :
    Legal v (path v r i j) :=
  ⟨visit_valid a small _,a.above hi (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))⟩

theorem path_covers (v : Shape) (r : Radix.Key) (i j : ℕ) : covers r i (path v r i j) :=
  ⟨visit_inside _ _ _,above_mem _ _⟩

theorem path_step (v : Shape) (r : Radix.Key) (i : ℕ) (hj : j < changes v) :
    step v (path v r i j) = j := by
  have h : j/stride v < boxes v :=
    (Nat.div_lt_iff_lt_mul (k := stride v) (Nat.succ_pos _)).mpr hj
  simp only [step,path,above,visit_serial v r h,Nat.mul_comm _ (stride v),Nat.div_add_mod]

theorem Legal.step_lt (a : Legal v u) : step v u < changes v :=
  Guide.code_lt (Nat.lt_succ_of_le a.2.1) a.1.serial_lt

theorem Legal.path_eq (a : Legal v u) (b : covers r i u) :
    path v r i (step v u) = u := by
  have lt : u.2.1 < stride v := Nat.lt_succ_of_le a.2.1
  simp only [path,step,Guide.code_div _ lt,Guide.code_mod _ lt,
    visit_recover a.1 b.1,above_eq b.2]

theorem Legal.children (a : Legal v u) (p : 0 < u.2.1) : Legal v (left u) ∧ Legal v (right u) :=
  ⟨⟨a.1,(a.2.children p).1⟩,⟨a.1,(a.2.children p).2⟩⟩

theorem children_step (v : Shape) (p : 0 < u.2.1) :
    step v (left u)+1 = step v u ∧ step v (right u)+1 = step v u := by
  simp only [step,left,right,left_height,right_height]
  omega

theorem covers_child (p : 0 < u.2.1) :
    covers r i u ↔ covers r i (left u) ∨ covers r i (right u) := by
  simp only [covers,left,right,Block.union p,and_or_left]

end GMP.Near.Cell

namespace GMP.Near.Cell

open GMP.Near.Micro GMP.Queries.Digit GMP.Near.Fixed GMP.Near.Bins

variable {X : Type} {w f g : X → ℕ}

def aboveCode (r : Formula Bit f) (l : Formula Bit g) (small : Poly w g) :
    Code w (fun x => above (f x) (g x)) :=
  (Code.fixed _ l).both ((Code.fixed _ r).div (Geo.powerCode l small))

abbrev Path := Shape × Radix.Key × ℕ × ℕ

def stage (x : Path) := path x.1 x.2.1 x.2.2.1 x.2.2.2
def height (x : Path) := x.1.1
def levels (x : Path) := parts (stride x.1) (x.2.2.2/stride x.1)

def branchCode (i : ℕ) (hi : i < 4) :
    Code height (fun x : Path => above (axis x.2.1 i) (axis (levels x) i)) := by
  have bounded : Poly height (fun x => axis (levels x) i) :=
    (Poly.param _).mono (fun x => Nat.le_of_lt_succ (parts_small (Nat.succ_pos _) _ _ hi))
  exact aboveCode (by fixed_formula) (by fixed_formula) bounded

def stageCode : Code height stage := by
  let u := (branchCode 0 (by decide)).both ((branchCode 1 (by decide)).both
    ((branchCode 2 (by decide)).both (branchCode 3 (by decide))))
  have small : Poly height (fun x : Path => x.2.2.2%stride x.1) :=
    (Poly.param _).mono (fun x => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))
  exact u.both (aboveCode (by fixed_formula) (by fixed_formula) small)

def keyFormula : Formula Bit (fun v : Shape × Node => key v.1 v.2) := by fixed_formula
def nodeFormula : Formula Bit (fun v : Shape × ℕ => atNode v.1 v.2) := by fixed_formula
def keysFormula : Formula Bit (fun v : Shape × Node =>
    (key v.1 v.2,key v.1 (left v.2),key v.1 (right v.2))) := by fixed_formula

theorem changes_eq (v : Shape) : changes v = (v.1+1)^5 := by
  rw [changes,boxes,fourth_eq,Nat.pow_succ]
  rfl

end GMP.Near.Cell
