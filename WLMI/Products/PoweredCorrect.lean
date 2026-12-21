import WLMI.Products.CollapseWays
import WLMI.Products.CoordLoops

/-! # Copying between ordinary and blocked layouts -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E N H B w J i j r u v : ℕ}

namespace Power
variable {P M D S : ℕ}

variable {x y z : ℕ}

def place (P x y H M j d : ℕ) (X : Tab K m n) : Vec K P :=
  fun q => load x y H d (readTab X) ((q.val%M)/j) ((q.val%M)%j) (q.val/M)

theorem place_ok (hp : 0 < P) (x y j : ℕ) (X : Tab K m n) (h : H^d*M ≤ P) :
    Holds hp M (place P x y H M j d X) (input x y H d (readTab X) (· / j) (· % j)) := by
  intro a ha v
  unfold place input
  rw [addr_val hp ((mark_lt ha v).trans_le h),mark_mod ha,mark_div ha]

theorem short_ok (hp : 0 < P) (x y : ℕ) (X : Tab K m n) (h : H^d*M ≤ P) :
    Holds hp M (place P x y H M 1 d X) (input x y H d (readTab X) id (fun _ => 0)) := by
  simpa only [Nat.div_one,Nat.mod_one,id_eq,show (fun a : ℕ => a) = id from rfl]
    using place_ok hp x y 1 X h

theorem short_turn (hp : 0 < P) (x y : ℕ) (X : Tab K m n) (h : H^d*M ≤ P) :
    Holds hp M (place P x y H M 1 d (turn X))
      (input x y H d (fun i j => readTab X j i) id (fun _ => 0)) := by
  have e : readTab (turn X) = fun i j => readTab X j i := by
    funext i j
    unfold readTab turn
    split_ifs <;> rfl
  rw [←e]
  exact short_ok hp _ _ _ h

def undo (hp : 0 < P) (x y H M j d : ℕ) (V : Vec K P) : Tab K m n :=
  fun a b => V (addr hp ((block y d b.val + j*block x d a.val) +
    M*address x y H d (a.val % x^d) (b.val % y^d)))

theorem undo_long (hp : 0 < P) (hxy : x*y ≤ H) (hx : 0 < x) (hy : 0 < y)
    (hm : m ≤ x^d*i) (hn : n ≤ y^d*j) (V : Vec K P) (X : Data K H d)
    (hv : Holds hp (i*j) V X) (a : Fin m) (b : Fin n) :
    undo hp x y H (i*j) j d V a b =
      X (block y d b+j*block x d a) (combine hxy (localIndex hx d a,localIndex hy d b)) := by
  rw [← hv _ (pair_lt (block_lt hm a) (block_lt hn b)),mark,←address_eq]
  rfl

theorem undo_short (hp : 0 < P) (hxz : x*z ≤ H) (hx : 0 < x)
    (hm : m ≤ x^d*i) (hn : n ≤ z^d) (V : Vec K P) (X : Data K H d)
    (hv : Holds hp i V X) (a : Fin m) (b : Fin n) :
    undo hp x z H i 1 d V a b =
      X (block x d a) (combine hxz (localIndex hx d a,⟨b,b.isLt.trans_le hn⟩)) := by
  have e := b.isLt.trans_le hn
  have ez : block z d b = 0 := Nat.div_eq_of_lt e
  unfold undo
  rw [ez,one_mul,zero_add,Nat.mod_eq_of_lt e]
  rw [←hv _ (block_lt hm a),mark,←address_eq]
  rfl

end Power
end WLMI.Design
end

/-! # Charging every arithmetic operation on array addresses -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E N H B w J i j r u v : ℕ}

namespace Power
variable {P M D S : ℕ}

abbrev ReadIn (K : Type) (m n : ℕ) := Tab K m n × ℕ × ℕ
abbrev LoadIn (K : Type) (m n : ℕ) := (ℕ × ℕ × ℕ × ℕ) × Tab K m n × ℕ × ℕ
abbrev PlaceIn (K : Type) (m n : ℕ) := ℕ × ℕ × ℕ × ℕ × ℕ × Tab K m n

def readTabCode :
    Build K (fun z : ReadIn K m n => readTab z.1 z.2.1 z.2.2) 100 := by
  let u : Build K (fun z : ReadIn K m n × Fin m =>
      if h : z.1.2.2 < n then z.1.1 z.2 ⟨z.1.2.2,h⟩ else 0) 60 := by
    apply Build.limit
    · apply (Build.casesO (g:=fun (x : ReadIn K m n × Fin m) (j : Fin n) => x.1.1 x.2 j)
        ((atom .fst).proj₂.proj₂.seq (atom (.inside n))) (atom .kzero)
        (Build.read (Build.read (atom .fst).proj₁.proj₁ (atom .fst).proj₂) (atom .snd))).equal
      intro z
      split_ifs <;> rfl
    · norm_num
  apply Build.limit
  · apply (Build.casesO (g:=fun (x : ReadIn K m n) (i : Fin m) =>
        if h : x.2.2 < n then x.1 i ⟨x.2.2,h⟩ else 0)
      ((atom .snd).proj₁.seq (atom (.inside m))) (atom .kzero) u).equal
    intro z
    unfold readTab
    split_ifs <;> rfl
  · norm_num

def loadCost (d : ℕ) := 500+3*digitTime d+d*100

def loadCode (d : ℕ) :
    Build K (fun z : LoadIn K m n =>
      load z.1.1 z.1.2.1 z.1.2.2.1 d (readTab z.2.1) z.2.2.1 z.2.2.2 z.1.2.2.2)
      (loadCost d) := by
  apply Build.limit
  · exact Build.cond ((atom .fst).seq (withinCode d))
      (((atom .snd).proj₁.pair
        ((nadd ((atom .fst).seq (xCode d))
          (mulC (powC d (atom .fst).proj₁) (atom .snd).proj₂.proj₁)).pair
        (nadd ((atom .fst).proj₂.seq (yCode d))
          (mulC (powC d (atom .fst).proj₂.proj₁) (atom .snd).proj₂.proj₂)))).seq
          readTabCode) (atom .kzero)
  · simp only [loadCost,digitTime]; ring_nf; omega

def placeCost (d P : ℕ) := 1+P*(250+loadCost d)

def placeCode (P d : ℕ) :
    Build K (fun z : PlaceIn K m n =>
      place P z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 d z.2.2.2.2.2) (placeCost d P) := by
  let s : Build K (fun z : PlaceIn K m n × Fin P =>
      ((z.1.1,z.1.2.1,z.1.2.2.1,z.2.val/z.1.2.2.2.1),z.1.2.2.2.2.2,
       (z.2.val%z.1.2.2.2.1)/z.1.2.2.2.2.1,(z.2.val%z.1.2.2.2.1)%z.1.2.2.2.2.1))
      240 := by
    apply Build.limit
    · indexes
    · decide
  apply Build.limit
  · exact Build.table (s.seq (loadCode d))
  · unfold placeCost; ring_nf; omega

mirror_code WLMI.Design.Power.readTabCode
mirror_code WLMI.Design.Power.loadCode
mirror_code WLMI.Design.Power.placeCode

end Power
end WLMI.Design
end

/-! # Reading the final rectangular answer out of the padded vector -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E N H B w J i j r u v : ℕ}

namespace Power
variable {P M D S : ℕ}

abbrev UndoIn (K : Type) (P : ℕ) := ℕ × ℕ × ℕ × ℕ × ℕ × Vec K P
abbrev Cell (K : Type) (P m n : ℕ) := (UndoIn K P × Fin m) × Fin n

def outputCost (d m n : ℕ) := 1+m*(4+n*(600+d*200+digitTime d))

def undoCode (hp : 0 < P) (m n d : ℕ) :
    Build K (fun z : UndoIn K P => undo (m:=m) (n:=n)
      hp z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 d z.2.2.2.2.2)
      (outputCost d m n) := by
  let c : Build K (fun z : Cell K P m n =>
      (z.1.1.1,z.1.1.2.1,z.1.1.2.2.1,z.1.2.val%z.1.1.1^d,z.2.val%z.1.1.2.1^d))
      (200+d*100) := by
    apply Build.limit
    · radices
    · omega
  let b : Build K (fun z : Cell K P m n =>
      block z.1.1.2.1 d z.2.val + z.1.1.2.2.2.2.1*block z.1.1.1 d z.1.2.val)
      (200+d*100) := by
    apply Build.limit
    · unfold block
      radices
    · omega
  apply Build.limit
  · unfold undo
    apply Build.table
    apply Build.table
    exact Build.read (atom .fst).proj₁.proj₂.proj₂.proj₂.proj₂.proj₂
        (addrC hp (nadd b (mulC (atom .fst).proj₁.proj₂.proj₂.proj₂.proj₁
          (c.seq (addressCode d)))))
  · unfold outputCost; ring_nf; omega

mirror_code WLMI.Design.Power.undoCode

end Power
end WLMI.Design
end

/-! # Safety hypotheses for both orientations of the same rectangular operation -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E N H B w J i j r u v : ℕ}

namespace Power
variable {P M D S : ℕ}

variable {R x y z : ℕ}

abbrev Pack (K : Type) (N : ℕ) := ℕ × ℕ × Recipe K N

structure Prepared (hn : 0 < N) (P m n w z d R : ℕ) (i j : ℕ) (p : Recipe K N) : Prop where
  xp : 0 < p.1.1
  yp : 0 < p.1.2.1
  height : 0 < p.1.2.2
  small : p.1.2.2 ≤ N
  depth : R ≤ N
  left : m ≤ p.1.1^d*i
  right : n ≤ p.1.2.1^d*j
  tip : w ≤ z^d
  long_i : p.1.2.2 ≤ i
  long_j : p.1.2.2 ≤ j
  space : p.1.2.2^d*(i*j) ≤ P
  sparse : Affordable p.1.2.2 hn p.2.1 R
  xy : p.1.1*p.1.2.1 ≤ p.1.2.2
  yz : p.1.2.1*z ≤ p.1.2.2
  xz : p.1.1*z ≤ p.1.2.2
  formula : IsProduct xy yz xz
    (compose (plates p.1.2.2 hn p.2.1) R)
    (square p.1.2.2 hn p.2.2.1) (square p.1.2.2 hn p.2.2.2)

namespace Prepared
variable {hn : 0 < N} {p : Recipe K N} (e : Prepared hn P m n w z d R i j p)
include e

theorem fee_i : p.1.2.2^d*i*p.1.2.2 ≤ P := by
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left i e.long_j)).trans e.space

theorem fee_j : p.1.2.2^d*j*p.1.2.2 ≤ P := by
  rw [mul_assoc,mul_comm j]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right j e.long_i)).trans e.space

theorem holds_j : p.1.2.2^d*j ≤ P := (Nat.le_mul_of_pos_right _ e.height).trans e.fee_j
theorem holds_i : p.1.2.2^d*i ≤ P := (Nat.le_mul_of_pos_right _ e.height).trans e.fee_i

theorem jpos : 0 < j := e.height.trans_le e.long_j
theorem fits : j ≤ P := (Nat.le_mul_of_pos_left _ (pow_pos e.height d)).trans e.holds_j

end Prepared

def calcLeft (hn : 0 < N) (hp : 0 < P) (z d R i j : ℕ)
    (p : Recipe K N) (X : Tab K m n) (Y : Tab K n w) : Tab K m w :=
  let U := amplify hn hp p.1.2.2 (i*j) R d p.2.1
    (place P p.1.1 p.1.2.1 p.1.2.2 (i*j) j d X)
  let V := dense hn hp p.1.2.2 j d p.2.2.1 (place P p.1.2.1 z p.1.2.2 j 1 d Y)
  let W := dense hn hp p.1.2.2 i d (turn p.2.2.2) (togetherVec hp i j U V)
  undo hp p.1.1 z p.1.2.2 i 1 d W

def calcRight (hn : 0 < N) (hp : 0 < P) (z d R i j : ℕ)
    (p : Recipe K N) (X : Tab K m w) (Y : Tab K w n) : Tab K m n :=
  let W := dense hn hp p.1.2.2 i d p.2.2.2 (place P p.1.1 z p.1.2.2 i 1 d X)
  let V := dense hn hp p.1.2.2 j d p.2.2.1 (place P p.1.2.1 z p.1.2.2 j 1 d (turn Y))
  let U := amplify hn hp p.1.2.2 (i*j) R d (turnBook hn R p.2.1) (exposed hp i j W V)
  undo hp p.1.1 p.1.2.1 p.1.2.2 (i*j) j d U

end Power
end WLMI.Design
end

/-! # End-to-end correctness on every input and every accepted formula -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E N H B w J i j r u v : ℕ}

namespace Power
variable {P M D S : ℕ}
variable {R x y z : ℕ}

variable (hn : 0 < N) (hp : 0 < P) {p : Recipe K N}

theorem calcLeft_eq (e : Prepared hn P m n w z d R i j p)
    (X : Tab K m n) (Y : Tab K n w) :
    calcLeft hn hp z d R i j p X Y = MM.mul X Y := by
  have hu := sparse_ok hn hp e.height e.small e.space p.2.1 e.sparse _ _
    (place_ok hp p.1.1 p.1.2.1 j X e.space)
  have hv := dense_ok hn hp e.height e.small e.fee_j p.2.2.1 _ _ (short_ok hp p.1.2.1 z Y e.holds_j)
  have hw := dense_ok hn hp e.height e.small e.fee_i (turn p.2.2.2) _ _
    (together_ok hp _ _ _ _ hu hv e.space e.jpos e.fits)
  funext a b
  exact (undo_short hp e.xz e.xp e.left e.tip _ _ hw a b).trans
    (first_result e.formula X Y e.right e.xp a b (b.isLt.trans_le e.tip))

theorem calcRight_eq (e : Prepared hn P m n w z d R i j p)
    (X : Tab K m w) (Y : Tab K w n) :
    calcRight hn hp z d R i j p X Y = MM.mul X Y := by
  have hw := dense_ok hn hp e.height e.small e.fee_i p.2.2.2 _ _ (short_ok hp p.1.1 z X e.holds_i)
  have hv := dense_ok hn hp e.height e.small e.fee_j p.2.2.1 _ _ (short_turn hp p.1.2.1 z Y e.holds_j)
  have hu := reverse_ok hn hp e.height e.small e.space p.2.1 e.sparse e.depth _ _
    (exposed_ok hp _ _ _ _ hw hv e.space)
  funext a b
  exact (undo_long hp e.xy e.xp e.yp e.left e.right _ _ hu a b).trans
    (second_result e.formula X Y e.tip e.right e.xp e.yp a b)

end Power
end WLMI.Design
end
