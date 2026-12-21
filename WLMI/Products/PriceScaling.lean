import WLMI.Products.RowsOf
import WLMI.Products.ProductNodes
import WLMI.Tensors.ProductInterface

/-! # A fixed search expression at the rectangular rates -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E H B w J i j r u v : ℕ}

structure Factory where
  a : ℕ
  b : ℕ
  c : ℕ
  E : ℕ
  rate : Rates a b c
  f : Expr settings recipe
  size : ℕ
  threshold : ∀ p : Stage, p.large size → ∀ w,
    Valid p.pos (limits a b c E p.t) (f.eval p.pos p.seed w (limits a b c E p.t))

theorem factory : Nonempty Factory := by
  obtain ⟨a,b,c,f,⟨g⟩⟩ := tradeoff
  obtain ⟨s⟩ := g.capsule
  obtain ⟨E,e,h⟩ := s.builder
  obtain ⟨d,m⟩ := at_stages.mp h
  exact ⟨a,b,c,E,f,e,d,m⟩

namespace Factory
variable (F : Factory)

def N (t : ℕ) := (2^t)^(F.size+1)
theorem Npos (t : ℕ) : 0 < F.N t := by unfold N; positivity
theorem scale (t : ℕ) : (2^t)^F.size ≤ F.N t :=
  Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)

def bounds (t : ℕ) := limits F.a F.b F.c F.E t
def find (t : ℕ) (hl : 0 < l) (s : Alphabet K l) :=
  runSmall F.f t (F.Npos t) hl (F.bounds t) s

theorem valid (h : F.size ≤ t) (hl : 0 < l) (e : t ≤ l) (s : Weave.Good K l) :
    Valid (F.Npos t) (F.bounds t) (F.find t hl s.val) := by
  let p : Stage := ⟨t,F.N t,F.Npos t,⟨Twin.world K,trim e s.val,trim_distinct e s.property⟩⟩
  have hq := F.threshold p ⟨h,F.scale t⟩ (fun _ => 0)
  unfold find runSmall
  rw [seed_eq (F.Npos t) hl e s]
  exact hq

theorem absorb {g : ℕ → ℕ} (h : Poly g) : Expo (fun t => g (F.N t)) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨r,hr⟩ := eventually_atTop.mp he
  refine ⟨(F.size+1)*e,?_⟩
  filter_upwards [eventually_ge_atTop r] with t ht
  rw [pow_mul]
  apply hr
  apply (ht.trans Nat.lt_two_pow_self.le).trans
  exact Nat.le_self_pow (by omega) _

end Factory
end WLMI.Design
end

/-! # Compiled products and a common running-time bound -/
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

set_option maxHeartbeats 1200000

abbrev PairIn (K : Type) (N m n w : ℕ) := Pack K N × Tab K m n × Tab K n w

def calcPrice (d R N P m n w : ℕ) :=
  1000 + 2*placeCost d P + amplifyCost R d N P + 2*denseCost d N P +
  turnTime N N + bookTime N + turnTime w n + 900*P +
  outputCost d m n + outputCost d m w

def leftCode (hn : 0 < N) (hp : 0 < P) (z d R : ℕ) :
    Build K (fun s : PairIn K N m n w =>
      calcLeft hn hp z d R s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2)
      (calcPrice d R N P m n w) := by
  apply Build.limit
  · dsimp only [calcLeft]
    rectangular
  · unfold calcPrice; omega

def rightCode (hn : 0 < N) (hp : 0 < P) (z d R : ℕ) :
    Build K (fun s : PairIn K N m w n =>
      calcRight hn hp z d R s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2)
      (calcPrice d R N P m n w) := by
  apply Build.limit
  · dsimp only [calcRight]
    rectangular
  · unfold calcPrice; omega

mirror_code WLMI.Design.Power.leftCode
mirror_code WLMI.Design.Power.rightCode

end Power
end WLMI.Design
end

/-! # Computing the block counts from the generated dimensions -/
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

def copies (q m x d : ℕ) := q+m/x^d

def arrange (d q m n : ℕ) (p : Recipe K N) : Pack K N :=
  (copies q m p.1.1 d,copies q n p.1.2.1 d,p)

def arrangeCode (d q m n : ℕ) :
    Build K (arrange (K:=K) (N:=N) d q m n) (100+d*100) := by
  apply Build.limit
  · exact (nadd (natural q) (divC (natural m) (powC d (atom .fst).proj₁))).pair
      ((nadd (natural q) (divC (natural n) (powC d (atom .fst).proj₂.proj₁))).pair
        (atom .copy))
  · omega

abbrev Matrices (K : Type) (l m n w : ℕ) := Alphabet K l × Tab K m n × Tab K n w

def leftValue (hn : 0 < N) (hp : 0 < P) (z d R q : ℕ)
    (f : Alphabet K l → Recipe K N) (s : Matrices K l m n w) : Tab K m w :=
  let y := arrange d q m n (f s.1)
  calcLeft hn hp z d R y.1 y.2.1 y.2.2 s.2.1 s.2.2

def rightValue (hn : 0 < N) (hp : 0 < P) (z d R q : ℕ)
    (f : Alphabet K l → Recipe K N) (s : Matrices K l m w n) : Tab K m n :=
  let y := arrange d q m n (f s.1)
  calcRight hn hp z d R y.1 y.2.1 y.2.2 s.2.1 s.2.2

def bill (u d R N P m n w : ℕ) := u+110+d*100+calcPrice d R N P m n w

def leftProgram (hn : 0 < N) (hp : 0 < P) (z d R q : ℕ)
    {f : Alphabet K l → Recipe K N} (p : Build K f u) :
    Build K (leftValue (m:=m) (n:=n) (w:=w) hn hp z d R q f)
      (bill u d R N P m n w) := by
  apply Build.limit
  · exact ((((atom .fst).seq p).seq (arrangeCode d q m n)).pair (atom .snd)).seq
      (leftCode hn hp z d R)
  · unfold bill; omega

def rightProgram (hn : 0 < N) (hp : 0 < P) (z d R q : ℕ)
    {f : Alphabet K l → Recipe K N} (p : Build K f u) :
    Build K (rightValue (m:=m) (n:=n) (w:=w) hn hp z d R q f)
      (bill u d R N P m n w) := by
  apply Build.limit
  · exact ((((atom .fst).seq p).seq (arrangeCode d q m n)).pair (atom .snd)).seq
      (rightCode hn hp z d R)
  · unfold bill; omega

mirror_code WLMI.Design.Power.arrangeCode
mirror_code WLMI.Design.Power.leftProgram
mirror_code WLMI.Design.Power.rightProgram

end Power
end WLMI.Design
end

/-! # A single pair of product programs over every field -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Model Model.Build WLMI.Flag
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {l m n t d a b c E H B w J i j r u v : ℕ}

open Power
namespace Factory
variable (F : Factory) {P R q z T : ℕ}

set_option maxHeartbeats 600000

def setup (t : ℕ) := smallTime F.f (F.N t)
def target (t : ℕ) := 2^(F.c*t)
def depth (t : ℕ) := t^F.E
def price (t d P m n w : ℕ) := bill (F.setup t) d (F.depth t) (F.N t) P m n w

def Qualified (t d P m n w q : ℕ) (hl : 0 < l) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (s : Weave.Good K l),
    let p := F.find t hl s.val
    Prepared (F.Npos t) P m n w (F.target t) d (F.depth t)
      (copies q m p.1.1 d) (copies q n p.1.2.1 d) p

def generator (t : ℕ) (hl : 0 < l) :
    Build K (F.find (K:=K) t hl) (F.setup t) :=
  smallCode F.f t (F.Npos t) hl (F.bounds t)

def productLeft (hp : 0 < P) (hl : 0 < l) (e : F.Qualified t d P m n w q hl) :
    Weave.Product K l m n w (F.price t d P m n w) where
  call := leftValue (F.Npos t) hp (F.target t) d (F.depth t) q (F.find t hl)
  code := leftProgram (F.Npos t) hp (F.target t) d (F.depth t) q (F.generator t hl)
  ok s X Y := calcLeft_eq (F.Npos t) hp (e K s) X Y

def productRight (hp : 0 < P) (hl : 0 < l) (e : F.Qualified t d P m n w q hl) :
    Weave.Product K l m w n (F.price t d P m n w) where
  call := rightValue (F.Npos t) hp (F.target t) d (F.depth t) q (F.find t hl)
  code := rightProgram (F.Npos t) hp (F.target t) d (F.depth t) q (F.generator t hl)
  ok s X Y := calcRight_eq (F.Npos t) hp (e K s) X Y

def commonLeft (hp : 0 < P) (hl : 0 < l) (e : F.Qualified t d P m n w q hl) :
    CommonProduct l m n w (F.price t d P m n w) where
  get _ := F.productLeft hp hl e
  paired _ _ S := ⟨Twin.Proofs.WLMI.Design.Power.leftProgram S (F.Npos t)
    hp (F.target t) d (F.depth t) q (F.generator t hl) (F.generator t hl)
    (smallPaired F.f t (F.Npos t) hl (F.bounds t) S),trivial⟩

def commonRight (hp : 0 < P) (hl : 0 < l) (e : F.Qualified t d P m n w q hl) :
    CommonProduct l m w n (F.price t d P m n w) where
  get _ := F.productRight hp hl e
  paired _ _ S := ⟨Twin.Proofs.WLMI.Design.Power.rightProgram S (F.Npos t)
    hp (F.target t) d (F.depth t) q (F.generator t hl) (F.generator t hl)
    (smallPaired F.f t (F.Npos t) hl (F.bounds t) S),trivial⟩

end Factory
end WLMI.Design
end

/-! # Linear dependence on the large array capacity -/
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

private def Below (P x y : ℕ) := x ≤ y*P

private theorem fixed (hp : 0 < P) {x : ℕ} : Below P x x := Nat.le_mul_of_pos_right _ hp

private theorem add {a b c d : ℕ} (f : Below P a c) (g : Below P b d) :
    Below P (a+b) (c+d) := by
  unfold Below at *
  rw [add_mul]
  exact Nat.add_le_add f g

private theorem times {a b : ℕ} (e : Below P a b) (x : ℕ) :
    Below P (x*a) (x*b) := by
  unfold Below at *
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ e

private theorem out (hp : 0 < P) (hm : m ≤ P) (hs : m*n ≤ P) :
    Below P (outputCost d m n) (outputCost d 1 1) := by
  unfold outputCost
  apply add (fixed hp)
  rw [mul_add,one_mul]
  apply add
  · unfold Below; omega
  · unfold Below
    rw [←mul_assoc,one_mul,mul_comm _ P]
    exact Nat.mul_le_mul_right _ hs

private theorem deep (hp : 0 < P) (h : N ≤ P) (h₂ : N*N ≤ P) :
    Below P (amplifyCost R d N P) (amplifyCost R d 1 1) := by
  unfold amplifyCost chainCost
  apply add (fixed hp)
  apply times
  apply add (fixed hp)
  apply add (fixed hp)
  apply times
  apply add (fixed hp)
  unfold Below sendCost
  ring_nf at *
  omega

private theorem side (hp : 0 < P) (h : N ≤ P) (h₂ : N*N ≤ P) :
    Below P (denseCost d N P) (denseCost d 1 1) := by
  unfold denseCost
  apply add _ (deep hp h h₂)
  unfold Below; omega

theorem bill_bound (hp : 0 < P) (hu : u ≤ P)
    (hm : m ≤ P) (hn : n ≤ P) (hs : m*n ≤ P) (ht : m*w ≤ P) (hw : w*n ≤ P)
    (h : N ≤ P) (h₂ : N^2 ≤ P) (h₃ : N^3 ≤ P) (d R : ℕ) :
    bill u d R N P m n w ≤ bill 1 d R 1 1 1 1 1 * P := by
  change Below P _ (bill 1 d R 1 1 1 1 1)
  rw [sq] at h₂
  unfold bill calcPrice
  apply add
  · apply add _ (fixed hp)
    unfold Below; omega
  apply add _ (out hp hm ht)
  apply add _ (out hp hm hs)
  apply add _ (by unfold Below; omega)
  apply add _ (by unfold Below turnTime; ring_nf at hw ⊢; omega)
  apply add _ (by unfold Below bookTime turnTime; ring_nf at h₂ ⊢; omega)
  apply add _ (by unfold Below turnTime; ring_nf at h₂ ⊢; omega)
  apply add _ (times (side hp h h₂) _)
  apply add _ (deep hp h h₂)
  apply add (fixed hp)
  apply times
  unfold placeCost
  apply add (fixed hp)
  unfold Below
  rw [one_mul,mul_comm]

theorem bill_poly (d : ℕ) {g : ℕ → ℕ} (h : Poly g) :
    Poly (fun J => bill 1 d (g J) 1 1 1 1 1) := by
  have f : Poly (fun J => chainCost (g J) 1 1) :=
    (Poly.const 20).add (h.mul (Poly.const (103+sendCost 1 1)))
  have a : Poly (fun J => amplifyCost (g J) d 1 1) :=
    (Poly.const 30).add ((Poly.const d).mul ((Poly.const (200+d*50)).add f))
  have e (k : ℕ) : Poly (fun J => k+amplifyCost (g J) d 1 1) := (Poly.const k).add a
  unfold bill calcPrice
  apply Poly.add (Poly.const _)
  exact (((((((e _).add (Poly.const _)).add (Poly.const _)).add (Poly.const _)).add
    (Poly.const _)).add (Poly.const _)).add (Poly.const _)).add (Poly.const _)

end Power
end WLMI.Design
end
