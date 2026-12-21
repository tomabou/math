import WLMI.Tensors.ProductInterface
import WLMI.Tensors.WireGrowth

/-!
# Fixed programs for generating tables

A schema is a finite expression, shared for all bounds N and all fields.
The table and fold run over exactly N cells. A named parameter is an
integer input slot, not a function that can be queried by the program.
A later search will range over all simultaneous assignments of the slots.
-/
noncomputable section
namespace WLMI.Design
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {M N n k i j t u : ℕ}

inductive Ty
  | nat
  | real
  | bit
  | field
  | pair (a b : Ty)
  | tab (a : Ty)

infixr:65 " ⊗ₜ " => Ty.pair

abbrev Ty.val (K : Type) (N : ℕ) : Ty → Type
  | .nat => ℕ
  | .real => ℝ
  | .bit => Bool
  | .field => K
  | .pair A B => val K N A × val K N B
  | .tab A => Fin N → val K N A

inductive Op : Ty → Ty → Type
  | zero : Op X .nat
  | one : Op X .nat
  | add : Op (.nat ⊗ₜ .nat) .nat
  | sub : Op (.nat ⊗ₜ .nat) .nat
  | mul : Op (.nat ⊗ₜ .nat) .nat
  | div : Op (.nat ⊗ₜ .nat) .nat
  | mod : Op (.nat ⊗ₜ .nat) .nat
  | eq : Op (.nat ⊗ₜ .nat) .bit
  | le : Op (.nat ⊗ₜ .nat) .bit
  | yes : Op X .bit
  | no : Op X .bit
  | origin : Op X .real
  | unit : Op X .real
  | plus : Op (.real ⊗ₜ .real) .real
  | minus : Op (.real ⊗ₜ .real) .real
  | times : Op (.real ⊗ₜ .real) .real
  | recip : Op .real .real
  | compare : Op (.real ⊗ₜ .real) .bit
  | kzero : Op X .field
  | kone : Op X .field
  | kadd : Op (.field ⊗ₜ .field) .field
  | ksub : Op (.field ⊗ₜ .field) .field
  | kmul : Op (.field ⊗ₜ .field) .field
  | kinv : Op .field .field
  | test : Op .field .bit
  | fst : Op (X ⊗ₜ Y) X
  | snd : Op (X ⊗ₜ Y) Y
  | copy : Op X X

def Op.eval : {X Y : Ty} → Op X Y → Ty.val K N X → Ty.val K N Y
  | _,_,.zero,_ => (0:ℕ)
  | _,_,.one,_ => (1:ℕ)
  | _,_,.add,x => (x.1+x.2:ℕ)
  | _,_,.sub,x => (x.1-x.2:ℕ)
  | _,_,.mul,x => (x.1*x.2:ℕ)
  | _,_,.div,x => (x.1/x.2:ℕ)
  | _,_,.mod,x => (x.1%x.2:ℕ)
  | _,_,.eq,x => decide (x.1=x.2)
  | _,_,.le,x => decide (x.1≤x.2)
  | _,_,.yes,_ => true
  | _,_,.no,_ => false
  | _,_,.origin,_ => (0:ℝ)
  | _,_,.unit,_ => (1:ℝ)
  | _,_,.plus,x => (x.1+x.2:ℝ)
  | _,_,.minus,x => (x.1-x.2:ℝ)
  | _,_,.times,x => (x.1*x.2:ℝ)
  | _,_,.recip,x => (x⁻¹:ℝ)
  | _,_,.compare,x => decide (x.1≤x.2)
  | _,_,.kzero,_ => (0:K)
  | _,_,.kone,_ => (1:K)
  | _,_,.kadd,x => (x.1+x.2:K)
  | _,_,.ksub,x => (x.1-x.2:K)
  | _,_,.kmul,x => (x.1*x.2:K)
  | _,_,.kinv,x => (x⁻¹:K)
  | _,_,.test,x => decide (x=(0:K))
  | _,_,.fst,x => x.1
  | _,_,.snd,x => x.2
  | _,_,.copy,x => x

abbrev Name := ℕ → ℕ

inductive Expr : Ty → Ty → Type 1
  | atom (a : Op X Y) : Expr X Y
  | localGate {d b : ℕ} (p : Weave.ScalarFamily d b) : Expr X .field
  | slot (a : Name) : Expr X .nat
  | size : Expr X .nat
  | alphabet : Expr X (.tab .field)
  | seq (p : Expr X Y) (q : Expr Y Z) : Expr X Z
  | pair (p : Expr X Y) (q : Expr X Z) : Expr X (Y ⊗ₜ Z)
  | ite (c : Expr X .bit) (p q : Expr X Y) : Expr X Y
  | read (p : Expr X (.tab Y)) (i : Expr X .nat) : Expr X Y
  | table (p : Expr (X ⊗ₜ .nat) Y) : Expr X (.tab Y)
  | loop (p : Expr X Y) (q : Expr (X ⊗ₜ .nat ⊗ₜ Y) Y) : Expr X Y

def addr (h : 0 < N) (i : ℕ) : Fin N :=
  if hi : i < N then ⟨i,hi⟩ else ⟨0,h⟩

def iterate (f : ℕ → X' → X') (x : X') : ℕ → X'
  | 0 => x
  | i+1 => f i (iterate f x i)

variable (h : 0 < N) (s : Fin N → K) (w : Name → ℕ)

def Expr.eval : {X Y : Ty} → Expr X Y → Ty.val K N X → Ty.val K N Y
  | _,_,.atom a,x => a.eval x
  | _,_,.localGate p,_ => p.val (Twin.world K) (fun i => s (addr h i.val))
  | _,_,.slot a,_ => w a
  | _,_,.size,_ => N
  | _,_,.alphabet,_ => s
  | _,_,.seq p q,x => eval q (eval p x)
  | _,_,.pair p q,x => (eval p x,eval q x)
  | _,_,.ite c p q,x => if (eval c x : Bool) then eval p x else eval q x
  | _,_,.read p i,x => eval p x (addr h (eval i x))
  | _,_,.table p,x => fun i : Fin N => eval p (x,i.val)
  | _,_,.loop p q,x => iterate (fun i y => eval q (x,i,y)) (eval p x) N

end WLMI.Design
end

/-! # The primitive part of a table generator -/
noncomputable section
namespace WLMI.Design
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {M N n k i j t u : ℕ}

variable {L : Type} [Field L] [DecidableEq L] {X Y : Ty}

def Op.scalar : {X Y : Ty} → (a : Op X Y) → Atom K (a.eval (K:=K) (N:=N))
  | _,_,.zero => .nzero
  | _,_,.one => .oneNat
  | _,_,.add => .nadd
  | _,_,.sub => .nsub
  | _,_,.mul => .nmul
  | _,_,.div => .ndiv
  | _,_,.mod => .nmod
  | _,_,.eq => .neq
  | _,_,.le => .nle
  | _,_,.yes => .yes
  | _,_,.no => .no
  | _,_,.origin => .zero
  | _,_,.unit => .one
  | _,_,.plus => .add
  | _,_,.minus => .sub
  | _,_,.times => .rtimes
  | _,_,.recip => .rinv
  | _,_,.compare => .le
  | _,_,.kzero => .kzero
  | _,_,.kone => .kone
  | _,_,.kadd => .kadd
  | _,_,.ksub => .ksub
  | _,_,.kmul => .kmul
  | _,_,.kinv => .kinv
  | _,_,.test => .test
  | _,_,.fst => .fst
  | _,_,.snd => .snd
  | _,_,.copy => .copy

def Ty.rel (S : Twin.Link K L) (N : ℕ) : (X : Ty) → Twin.Link (X.val K N) (X.val L N)
  | .nat => Twin.same (A:=ℕ)
  | .real => Twin.same (A:=ℝ)
  | .field => S
  | .bit => Twin.same (A:=Bool)
  | .pair X Y => Twin.pair (rel S N X) (rel S N Y)
  | .tab X => Twin.vec (Fin N) (rel S N X)

theorem Op.paired (S : Twin.Link K L) (a : Op X Y) :
    Twin.Atomic S (X.rel S N) (Y.rel S N) a.scalar a.scalar := by
  cases a with
  | zero => exact .nzero
  | one => exact .oneNat
  | add => exact .nadd
  | sub => exact .nsub
  | mul => exact .nmul
  | div => exact .ndiv
  | mod => exact .nmod
  | eq => exact .neq
  | le => exact .nle
  | yes => exact .yes
  | no => exact .no
  | origin => exact .zero
  | unit => exact .one
  | plus => exact .add
  | minus => exact .sub
  | times => exact .rtimes
  | recip => exact .rinv
  | compare => exact .le
  | kzero => exact .kzero
  | kone => exact .kone
  | kadd => exact .kadd
  | ksub => exact .ksub
  | kmul => exact .kmul
  | kinv => exact .kinv
  | test => exact .test
  | fst => exact .fst
  | snd => exact .snd
  | copy => exact .copy

end WLMI.Design
end

/-! # Array access, tabulation, and forward iteration -/
noncomputable section
namespace WLMI.Design
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {M N n k i j t u : ℕ}

variable {A X Y Z : Type}

theorem loop_eq (n : ℕ) (f : ℕ → Y → Y) (y : Y) :
    (List.finRange n).foldr (fun i z => f (n-1-i.val) z) y = iterate f y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.foldr_cons,List.foldr_map,iterate]
    rw [← ih]
    have hx : (fun i : Fin n => f (n+1-1-i.succ.val)) =
        fun i : Fin n => f (n-1-i.val) := funext fun i => congrArg f (by rw [Fin.val_succ]; omega)
    simp only [Fin.val_zero,tsub_zero,Nat.add_sub_cancel]
    rw [show (fun i : Fin n => f (n-i.succ.val)) =
        fun i : Fin n => f (n-1-i.val) from hx]

def addrCode (h : 0 < N) : Build K (addr h) 12 := by
  apply ((Build.getD (atom (.inside N)) (atom (.index ⟨0,h⟩))).equal _).limit (by decide)
  intro i
  unfold addr; split <;> simp_all

def call {f : A × X → Y} {g : A × Y → Z}
    (p : Build K f t) (q : Build K g u) : Build K (fun x => g (x.1,f x)) (3+t+u) :=
  (((atom .fst).pair p).seq q).limit (by omega)

def vectorIn :
    Build K (fun p : (A × X) × Fin N => (p.1.1,p.1.2,p.2.val)) 14 :=
  (atom .fst).proj₁.pair ((atom .fst).proj₂.pair ((atom .snd).seq (atom .val)))

def vector {f : A × X × ℕ → Y} (p : Build K f t) :
    Build K (fun x : A × X => fun i : Fin N => f (x.1,x.2,i.val)) (1+N*(14+t+3)) :=
  table (vectorIn.seq p)

def cycleIn :
    Build K (fun p : (A × X) × Fin N × Y => (p.1.1,p.1.2,N-1-p.2.1.val,p.2.2)) 32 := by
  apply Build.limit (b:=32)
  · exact (atom .fst).proj₁.pair ((atom .fst).proj₂.pair
      ((((natural (N-1)).pair ((atom .snd).proj₁.seq (atom .val))).seq (atom .nsub)).pair
        (atom .snd).proj₂))
  · decide

def cycle {f : A × X → Y} {g : A × X × ℕ × Y → Y}
    (p : Build K f t) (q : Build K g u) :
    Build K (fun x : A × X => iterate (fun i y => g (x.1,x.2,i,y)) (f x) N)
      (1+(t+N*(32+u+3))) :=
  (fold (n:=N) (g:=fun x i y => g (x.1,x.2,N-1-i.val,y)) p (cycleIn.seq q)).equal
    fun x => loop_eq N (fun i y => g (x.1,x.2,i,y)) (f x)

mirror_code WLMI.Design.addrCode
mirror_code WLMI.Design.vectorIn
mirror_code WLMI.Design.vector
mirror_code WLMI.Design.cycleIn
mirror_code WLMI.Design.cycle

end WLMI.Design
end

/-! # Cost of a single table-generation expression -/
noncomputable section
namespace WLMI.Design
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {M N n k i j t u : ℕ}

variable {L : Type} [Field L] [DecidableEq L] {X Y Z : Ty}
abbrev Hub (K : Type) (N k : ℕ) := (Fin k → ℕ) × (Fin N → K)

def hub (S : Twin.Link K L) (N k : ℕ) : Twin.Link (Hub K N k) (Hub L N k) :=
  Twin.pair (Twin.vec (Fin k) Twin.same) (Twin.vec (Fin N) S)

def headIn {A : Type} (h : 0 < N) :
    Build K (fun z : Hub K N k × A => fun i : Fin n => z.1.2 (addr h i.val)) (1+n*(25+3)) :=
  table (Build.read (atom .fst).proj₁.proj₂ (((atom .snd).seq (atom .val)).seq (addrCode h)))

mirror_code WLMI.Design.headIn

def Expr.time (N : ℕ) : {X Y : Ty} → Expr X Y → ℕ
  | _,_,.atom _ => 4
  | _,_,.localGate (d:=d) (b:=b) _ => 1+d*(25+3)+b
  | _,_,.slot _ => 9
  | _,_,.size => 6
  | _,_,.alphabet => 4
  | _,_,.seq p q => 3+time N p+time N q
  | _,_,.pair p q => time N p+time N q+1
  | _,_,.ite c p q => time N c+1+(time N p+time N q)
  | _,_,.read p i => time N p+(time N i+12)+1+2
  | _,_,.table p => 1+N*(14+time N p+3)
  | _,_,.loop p q => 1+(time N p+N*(32+time N q+3))

variable (h : 0 < N) (ι : Name → Fin k)

def Expr.run (e : Expr X Y) (z : Hub K N k × X.val K N) : Y.val K N :=
  e.eval h z.1.2 (fun a => z.1.1 (ι a)) z.2

def Expr.impl (e : Expr X Y) : Build K (e.run (K:=K) h ι) (e.time N) := by
  induction e with
  | atom a => exact (Build.atom .snd).seq (Build.atom a.scalar)
  | localGate p => exact (headIn h).seq (p.impl (Twin.world K))
  | slot a => exact Build.read (Build.atom .fst).proj₁ (Build.atom (.index (ι a)))
  | size => exact (Build.atom .fst).proj₂.seq (Build.atom .len)
  | alphabet => exact (Build.atom .fst).proj₂
  | seq _ _ ip iq => have he := call ip iq; exact he
  | pair _ _ ip iq => exact ip.pair iq
  | ite c p q ic ip iq =>
    exact (branch ic ip iq).limit (by rw [time]; omega)
  | read _ _ ip ij => exact Build.read ip (ij.seq (addrCode h))
  | table _ ip => exact vector ip
  | loop _ _ ip iq => exact cycle ip iq

open Weave

theorem Expr.poly (e : Expr X Y) : Poly (fun N => e.time N) := by
  induction e with
  | atom | localGate | slot | size | alphabet => exact Poly.const _
  | seq _ _ ip iq => exact ((Poly.const 3).add ip).add iq
  | pair _ _ ip iq => exact (ip.add iq).add (Poly.const 1)
  | ite _ _ _ ic ip iq => exact (ic.add (Poly.const 1)).add (ip.add iq)
  | read _ _ ip ij =>
    exact ((ip.add (ij.add (Poly.const 12))).add (Poly.const 1)).add (Poly.const 2)
  | table _ ip =>
    exact (Poly.const 1).add (Poly.nat.mul (((Poly.const 14).add ip).add (Poly.const 3)))
  | loop _ _ ip iq =>
    exact (Poly.const 1).add (ip.add (Poly.nat.mul (((Poly.const 32).add iq).add (Poly.const 3))))

end WLMI.Design
end

/-! # The compiled expression has the same tree in every scalar field -/
noncomputable section
namespace WLMI.Design
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {M N n k i j t u : ℕ}

variable {L : Type} [Field L] [DecidableEq L] {X Y Z : Ty}
variable (h : 0 < N) (ι : Name → Fin k)
open Twin.Proofs

theorem Expr.paired (S : Twin.Link K L) (e : Expr X Y) :
    Twin.Program S (Twin.pair (hub S N k) (X.rel S N)) (Y.rel S N)
      (e.impl h ι).program (e.impl h ι).program := by
  induction e with
  | atom a => exact .seq (.atom .snd) (.atom (a.paired S))
  | @localGate X _ _ p =>
    exact .seq (Twin.Proofs.WLMI.Design.headIn S (X.rel S N) h)
      (p.twins (Twin.world K) (Twin.world L) S)
  | slot a => exact .seq (.pair (.seq (.atom .fst) (.atom .fst)) (.atom (.index (ι a)))) (.atom .read)
  | size => exact .seq (.seq (.atom .fst) (.atom .snd)) (.atom .len)
  | alphabet => exact .seq (.atom .fst) (.atom .snd)
  | seq p q ip iq => exact .seq (.pair (.atom .fst) ip) iq
  | pair p q ip iq => exact .pair ip iq
  | ite c p q ic ip iq => exact .branch ic ip iq
  | read p i ip ii =>
    exact .seq (.pair ip (.seq ii (Twin.Proofs.WLMI.Design.addrCode S h))) (.atom .read)
  | @table X Y p ip =>
    exact Twin.Proofs.WLMI.Design.vector S (hub S N k) (X.rel S N) (Y.rel S N)
      (p.impl h ι) (p.impl h ι) ip
  | @loop X Y p q ip iq =>
    exact Twin.Proofs.WLMI.Design.cycle S (hub S N k) (X.rel S N) (Y.rel S N)
      (p.impl h ι) (p.impl h ι) ip (q.impl h ι) (q.impl h ι) iq

end WLMI.Design
end

/-!
# Eliminating named parameters
Every fixed expression has only finitely many slots. On a table of size
N, trying all assignments thus costs a polynomial in N. The expression
cannot apply a name to a dynamically selected argument.
-/
noncomputable section
namespace WLMI.Design
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {M N n k i j t u : ℕ}
variable {L : Type} [Field L] [DecidableEq L] {X Y Z : Ty}
open Finset Function Weave
open scoped Classical

namespace Expr

def names : {X Y : Ty} → Expr X Y → Finset Name
  | _,_,.atom _ => ∅
  | _,_,.slot a => {a}
  | _,_,.size => ∅
  | _,_,.alphabet => ∅
  | _,_,.localGate _ => ∅
  | _,_,.seq p q => names p ∪ names q
  | _,_,.pair p q => names p ∪ names q
  | _,_,.read p i => names p ∪ names i
  | _,_,.ite c p q => names c ∪ (names p ∪ names q)
  | _,_,.table p => names p
  | _,_,.loop p q => names p ∪ names q

theorem same_eval (p : Expr X Y) (h : 0 < N) (s : Fin N → K)
    {a b : Name → ℕ} (hg : ∀ f ∈ p.names, a f = b f) :
    p.eval h s a = p.eval h s b := by
  induction p with
  | atom | localGate | size | alphabet => rfl
  | slot f => funext; simp only [eval,hg f (by simp [names])]
  | table p ih =>
    funext
    simp only [eval,ih hg]
  | ite c p q ic ip iq =>
    simp only [names,mem_union] at hg
    funext
    simp only [eval,ic (fun _ h => hg _ (.inl h)),ip (fun _ h => hg _ (.inr (.inl h))),
      iq (fun _ h => hg _ (.inr (.inr h)))]
  | seq p q ip iq | pair p q ip iq | read p q ip iq | loop p q ip iq =>
    simp only [names,mem_union] at hg
    funext
    simp only [eval,ip (fun _ h => hg _ (.inl h)),iq (fun _ h => hg _ (.inr h))]

def assign (N t : ℕ) : Name → ℕ := fun a => min (a t) (N-1)

def atHeight (p : Expr X Y) (h : 0 < N) (s : Fin N → K) (t : ℕ) :=
  p.eval h s (assign N t)

end Expr
end WLMI.Design
end
