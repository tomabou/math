import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Basic.ExistsUnique
import Mathlib.Order.Basic
import NR53.ViewReturn

/-!
A finite, typed, first order language. A variable may hold an array handle.
Pair formation, projections and wiring introduce no numerical operation.
There is no constructor for arbitrary Lean functions, test predicates or costs.
Arrays are indexed by natural numbers. A read of an array of arrays returns
a handle. Further reads are needed for its entries. An empty array carries
a default for unallocated cells. A write returns the new logical version.
-/

set_option autoImplicit false
namespace NR53

abbrev Mem (X : Type) := ℕ → X

def store {X : Type} (a : Mem X) (i : ℕ) (x : X) : Mem X :=
  fun j => if j = i then x else a j

@[simp] theorem store_same {X : Type} (a : Mem X) (i : ℕ) (x : X) :
    store a i x i = x := by simp [store]

theorem store_other {X : Type} (a : Mem X) {i j : ℕ} (x : X) (h : j ≠ i) :
    store a i x j = a j := by simp [store, h]

/-- A single program works at all dimensions. The constructor arguments
are subprograms and fixed scalar literals. Dimensions are runtime inputs. -/
inductive Code (F : Type) : Type → Type → Type 1 where
  | id {X} : Code F X X
  | fst {X Y} : Code F (X × Y) X
  | snd {X Y} : Code F (X × Y) Y
  | seq {X Y Z} (a : Code F X Y) (b : Code F Y Z) : Code F X Z
  | pair {X Y Z} (a : Code F X Y) (b : Code F X Z) : Code F X (Y × Z)
  | branch {X Y} (test : Code F X Bool) (yes no : Code F X Y) : Code F X Y
  | bit {X} (c : Bool) : Code F X Bool
  | num {X} (c : ℕ) : Code F X ℕ
  | int {X} (c : ℤ) : Code F X ℤ
  | lit {X} (c : F) : Code F X F
  | add : Code F (F × F) F
  | sub : Code F (F × F) F
  | mul : Code F (F × F) F
  | divSafe : Code F (F × F) F
  | isZero : Code F F Bool
  | plus : Code F (ℤ × ℤ) ℤ
  | minus : Code F (ℤ × ℤ) ℤ
  | scale : Code F (ℕ × ℤ) ℤ
  | half : Code F ℤ ℤ
  /-- The same scalar as a nonnegative length, saturated at zero.
  One zero literal, one comparison, and one branch. -/
  | clip : Code F ℤ ℕ
  | le : Code F (ℤ × ℤ) Bool
  | inc : Code F (ℕ × ℕ) ℕ
  | dec : Code F (ℕ × ℕ) ℕ
  | times : Code F (ℕ × ℕ) ℕ
  | quot : Code F (ℕ × ℕ) ℕ
  | rem : Code F (ℕ × ℕ) ℕ
  | lt : Code F (ℕ × ℕ) Bool
  | eq : Code F (ℕ × ℕ) Bool
  | empty {Y} : Code F Y (Mem Y)
  | get {Y} : Code F (Mem Y × ℕ) Y
  | put {Y} : Code F ((Mem Y × ℕ) × Y) (Mem Y)
  | loop {X S} (body : Code F ((X × ℕ) × S) S) : Code F ((X × ℕ) × S) S
  | halveLoop {S} (body : Code F (ℤ × S) S) : Code F (ℤ × S) S
  | divide {X Y S}
      (leaf : Code F X Y)
      (start : Code F (X × ℕ) (ℕ × S))
      (child : Code F (((X × ℕ) × ℕ) × S) X)
      (join : Code F ((((X × ℕ) × ℕ) × S) × Y) S)
      (finish : Code F ((X × ℕ) × S) Y) : Code F (X × ℕ) Y
  /-- In this block each read reserves the work of a scalar lookup. The
  only output channels are copied scalar records or vectors of them. -/
  | scope {X Y} (a : Scope.ReaderChip F X) (b : Scope.Seal F Y)
      (body : Code F (X × Scope.Sheets F) Y) : Code F ((X × ℕ) × ℕ) Y

variable {F X Y Z S : Type} [Field F] [DecidableEq F]

/-- The first guard is counted even on the empty range. Each iteration pays
for advancing the index, the next guard and exactly the executed body. -/
def iterations (body : (X × ℕ) × S → S × ℕ) (x : X) (s : S) : ℕ → S × ℕ
  | 0 => (s, 1)
  | n+1 =>
    let p := iterations body x s n
    let q := body ((x,n),p.1)
    (q.1,p.2 + q.2 + 2)

/-- Repeatedly halve a positive integer while it is at least two.
Each guard charges a literal, comparison and branch. Each true guard
also pays one division and the cost of the state update. The decreasing
measure is used only in the totality proof. -/
def halvings (body : ℤ × S → S × ℕ) (z : ℤ) (s : S) : S × ℕ :=
  if 2 ≤ z then
    let y := body (z,s)
    let v := halvings body (z/2) y.1
    (v.1,4+y.2+v.2)
  else (s,3)
termination_by z.toNat
decreasing_by omega

/-- One recursive algorithm. At depth d+1, the start code returns the
number of children and initial accumulator. Each child receives a problem
computed by the child code using the current accumulator. All children
run sequentially. The extra two operations at an internal node account
for the depth test and decrement. -/
def descend (leaf : X → Y × ℕ) (start : X × ℕ → (ℕ × S) × ℕ)
    (child : ((X × ℕ) × ℕ) × S → X × ℕ)
    (join : (((X × ℕ) × ℕ) × S) × Y → S × ℕ)
    (finish : (X × ℕ) × S → Y × ℕ) : ℕ → X → Y × ℕ
  | 0, x =>
    let r := leaf x
    (r.1, r.2+1)
  | d+1, x =>
    let b := start (x,d)
    let inner := fun t =>
      let u := child t
      let v := descend leaf start child join finish d u.1
      let a := join (t,v.1)
      (a.1,u.2+v.2+a.2)
    let m := iterations inner (x,d) b.1.2 b.1.1
    let y := finish ((x,d),m.1)
    (y.1,2+b.2+m.2+y.2)

/-- Internal evaluation in a block with the given per-read cost.
Only the syntax of the enclosing block may determine this cost. -/
def Code.metered : {A B : Type} → Code F A B → ℕ → A → B × ℕ
  | _, _, .id, _, x => (x,0)
  | _, _, .fst, _, x => (x.1,0)
  | _, _, .snd, _, x => (x.2,0)
  | _, _, .seq a b, q, x =>
    let y := (a.metered q) x
    let z := (b.metered q) y.1
    (z.1,y.2+z.2)
  | _, _, .pair a b, q, x =>
    let y := (a.metered q) x
    let z := (b.metered q) x
    ((y.1,z.1),y.2+z.2)
  | _, _, .branch t a b, q, x =>
    let u := (t.metered q) x
    let v := if u.1 then (a.metered q) x else (b.metered q) x
    (v.1,u.2 + 1 + v.2)
  | _, _, .bit c, _, _ => (c,1)
  | _, _, .num c, _, _ => (c,1)
  | _, _, .int c, _, _ => (c,1)
  | _, _, .lit c, _, _ => (c,1)
  | _, _, .add, _, x => (x.1+x.2,1)
  | _, _, .sub, _, x => (x.1-x.2,1)
  | _, _, .mul, _, x => (x.1*x.2,1)
  | _, _, .divSafe, _, x => if x.2 = 0 then (0,1) else (x.1/x.2,2)
  | _, _, .isZero, _, x => (decide (x = 0),1)
  | _, _, .plus, _, x => (x.1+x.2,1)
  | _, _, .minus, _, x => (x.1-x.2,1)
  | _, _, .scale, _, x => ((x.1:ℤ)*x.2,1)
  | _, _, .half, _, x => (x / 2,1)
  | _, _, .clip, _, x => (if x < 0 then 0 else x.toNat, 1+1+1)
  | _, _, .le, _, x => (decide (x.1 ≤ x.2),1)
  | _, _, .inc, _, x => (x.1+x.2,1)
  | _, _, .dec, _, x => (x.1-x.2,1)
  | _, _, .times, _, x => (x.1*x.2,1)
  | _, _, .quot, _, x => if x.2 = 0 then (0,1) else (x.1/x.2,2)
  | _, _, .rem, _, x => if x.2 = 0 then (x.1,1) else (x.1%x.2,2)
  | _, _, .lt, _, x => (decide (x.1 < x.2),1)
  | _, _, .eq, _, x => (decide (x.1 = x.2),1)
  | _, _, .empty, _, x => (fun _ => x,1)
  | _, _, .get, q, x => (x.1 x.2,q)
  | _, _, .put, _, x => (store x.1.1 x.1.2 x.2,1)
  | _, _, .loop body, q, x => iterations (body.metered q) x.1.1 x.2 x.1.2
  | _, _, .halveLoop body, q, x => halvings (body.metered q) x.1 x.2
  | _, _, .divide leaf start child join finish, q, x =>
    descend (leaf.metered q) (start.metered q) (child.metered q) (join.metered q) (finish.metered q) x.2 x.1
  | _, _, .scope a b p, q, x => Scope.invoke q a b p.metered x

/-- Each execution returns a value and its cost. With a zero divisor only the test is charged.
The quotient is zero and a natural-number remainder is the original dividend. -/
def Code.run : {A B : Type} → Code F A B → A → B × ℕ
  | _, _, .id, x => (x,0)
  | _, _, .fst, x => (x.1,0)
  | _, _, .snd, x => (x.2,0)
  | _, _, .seq a b, x =>
    let y := a.run x
    let z := b.run y.1
    (z.1,y.2+z.2)
  | _, _, .pair a b, x =>
    let y := a.run x
    let z := b.run x
    ((y.1,z.1),y.2+z.2)
  | _, _, .branch t a b, x =>
    let u := t.run x
    let v := if u.1 then a.run x else b.run x
    (v.1,u.2 + 1 + v.2)
  | _, _, .bit c, _ => (c,1)
  | _, _, .num c, _ => (c,1)
  | _, _, .int c, _ => (c,1)
  | _, _, .lit c, _ => (c,1)
  | _, _, .add, x => (x.1+x.2,1)
  | _, _, .sub, x => (x.1-x.2,1)
  | _, _, .mul, x => (x.1*x.2,1)
  | _, _, .divSafe, x => if x.2 = 0 then (0,1) else (x.1/x.2,2)
  | _, _, .isZero, x => (decide (x = 0),1)
  | _, _, .plus, x => (x.1+x.2,1)
  | _, _, .minus, x => (x.1-x.2,1)
  | _, _, .scale, x => ((x.1:ℤ)*x.2,1)
  | _, _, .half, x => (x / 2,1)
  | _, _, .clip, x => (if x < 0 then 0 else x.toNat, 1+1+1)
  | _, _, .le, x => (decide (x.1 ≤ x.2),1)
  | _, _, .inc, x => (x.1+x.2,1)
  | _, _, .dec, x => (x.1-x.2,1)
  | _, _, .times, x => (x.1*x.2,1)
  | _, _, .quot, x => if x.2 = 0 then (0,1) else (x.1/x.2,2)
  | _, _, .rem, x => if x.2 = 0 then (x.1,1) else (x.1%x.2,2)
  | _, _, .lt, x => (decide (x.1 < x.2),1)
  | _, _, .eq, x => (decide (x.1 = x.2),1)
  | _, _, .empty, x => (fun _ => x,1)
  | _, _, .get, x => (x.1 x.2,1)
  | _, _, .put, x => (store x.1.1 x.1.2 x.2,1)
  | _, _, .loop body, x => iterations body.run x.1.1 x.2 x.1.2
  | _, _, .halveLoop body, x => halvings body.run x.1 x.2
  | _, _, .divide leaf start child join finish, x =>
    descend leaf.run start.run child.run join.run finish.run x.2 x.1
  | _, _, .scope a b p, x => Scope.invoke 1 a b p.metered x

def Returns (p : Code F X Y) (x : X) (y : Y) (t : ℕ) : Prop := p.run x = (y,t)

theorem terminates (p : Code F X Y) (x : X) :
    ∃! yt : Y × ℕ, Returns p x yt.1 yt.2 := by
  exact ⟨p.run x, rfl, fun _ h => Eq.symm h⟩

theorem deterministic {p : Code F X Y} {x : X} {y z : Y} {t u : ℕ}
    (h : Returns p x y t) (g : Returns p x z u) : y = z ∧ t = u :=
  Prod.mk.inj (h.symm.trans g)

/-- A derived specification. The existential quantifier precedes all inputs.
Only the upper bound, never the actual cost, may be weakened. -/
def Computes (F : Type) [Field F] [DecidableEq F] (f : X → Y) (bound : X → ℕ) : Prop :=
  ∃ p : Code F X Y, ∀ x, (p.run x).1 = f x ∧ (p.run x).2 ≤ bound x

namespace Computes

variable {f : X → Y} {g : X → Z} {a b : X → ℕ}

theorem mono (h : Computes F f a) (le : ∀ x, a x ≤ b x) : Computes F f b := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun x => ⟨(hp x).1,Nat.le_trans (hp x).2 (le x)⟩⟩

theorem congr (h : Computes F f a) {g : X → Y} (e : ∀ x, f x = g x) :
    Computes F g a := by rw [← funext e]; exact h

theorem var : Computes F (fun x : X => x) (fun _ => 0) :=
  ⟨.id,fun _ => ⟨rfl,le_rfl⟩⟩

theorem left : Computes F (fun x : X × Y => x.1) (fun _ => 0) :=
  ⟨.fst,fun _ => ⟨rfl,le_rfl⟩⟩

theorem right : Computes F (fun x : X × Y => x.2) (fun _ => 0) :=
  ⟨.snd,fun _ => ⟨rfl,le_rfl⟩⟩

theorem seq {j : Y → Z} {c : Y → ℕ} (h : Computes F f a) (i : Computes F j c) :
    Computes F (fun x => j (f x)) (fun x => a x + c (f x)) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := i
  refine ⟨.seq p q,fun x => ?_⟩
  simp only [Code.run,(hp x).1]
  exact ⟨(hq _).1,Nat.add_le_add (hp x).2 (hq _).2⟩

theorem pair (h : Computes F f a) (i : Computes F g b) :
    Computes F (fun x => (f x,g x)) (fun x => a x + b x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := i
  refine ⟨.pair p q,fun x => ?_⟩
  exact ⟨congrArg₂ Prod.mk (hp x).1 (hq x).1,Nat.add_le_add (hp x).2 (hq x).2⟩

theorem branch {t : X → Bool} {g : X → Y} {c : X → ℕ} (ht : Computes F t c)
    (h : Computes F f a) (i : Computes F g b) :
    Computes F (fun x => if t x then f x else g x)
      (fun x => c x + 1 + if t x then a x else b x) := by
  obtain ⟨u,hu⟩ := ht
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := i
  refine ⟨.branch u p q,fun x => ?_⟩
  simp only [Code.run,(hu x).1]
  split
  · exact ⟨(hp x).1,Nat.add_le_add (Nat.add_le_add_right (hu x).2 _) (hp x).2⟩
  · exact ⟨(hq x).1,Nat.add_le_add (Nat.add_le_add_right (hu x).2 _) (hq x).2⟩

end Computes

end NR53
