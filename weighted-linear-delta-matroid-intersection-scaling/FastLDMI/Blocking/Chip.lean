import FastLDMI.Blocking.Deck
import LDMI.Machine

/-!
Scalar arithmetic for assembly and replay. An array is a previously
materialized dense table. Reading it uses an axis index. There is no
operation for applying arbitrary functions or for comparing payloads.
Sparse mutation uses the separate verified trie program.
-/
namespace FastLDMI.Blocking.Emit
open LDMI MM
variable {A B C D K X Y : Type} [Field K] [DecidableEq K] {n : ℕ}


inductive Op (K : Type) [Field K] [DecidableEq K] : {A B : Type} → (A → B) → Type 1 where
  | idOp {A} : Op K (@id A)
  | fstOp {A B} : Op K (@Prod.fst A B)
  | sndOp {A B} : Op K (@Prod.snd A B)
  | empty {A B} : Op K (fun _ : A => (none : Option B))
  | present {A} : Op K (@some A)
  | nil {A B} : Op K (fun _ : A => ([] : List B))
  | push {A} : Op K (fun z : A × List A => z.1 :: z.2)
  | l {A B} : Op K (@Sum.inl A B)
  | r {A B} : Op K (@Sum.inr A B)
  | src {A B} : Op K (fun _ : A => (Role.source : Role B))
  | enter {B} : Op K (@Role.step B)
  | leave {B} : Op K (fun z : ℕ × Option B => Role.out z.1 z.2)
  | bit {A} (b : Bool) : Op K (fun _ : A => b)
  | neg : Op K Bool.not
  | both : Op K (fun z : Bool × Bool => z.1 && z.2)
  | any : Op K (fun z : Bool × Bool => z.1 || z.2)
  | start {A} : Op K (fun _ : A => (0 : ℕ))
  | inc : Op K Nat.succ
  | plus : Op K (fun z : ℕ × ℕ => z.1 + z.2)
  | sub : Op K (fun z : ℕ × ℕ => z.1 - z.2)
  | lt : Op K (fun z : ℕ × ℕ => decide (z.1 < z.2))
  | eqNat : Op K (fun z : ℕ × ℕ => decide (z.1 = z.2))
  | rank {m} : Op K (@Fin.val m)
  | fin {m} : Op K (fun i : ℕ => if h : i < m then some (⟨i,h⟩ : Fin m) else none)
  | cast : Op K Int.ofNat
  | nat : Op K Int.toNat
  | addZ : Op K (fun z : ℤ × ℤ => z.1 + z.2)
  | subZ : Op K (fun z : ℤ × ℤ => z.1 - z.2)
  | eqZ : Op K (fun z : ℤ × ℤ => decide (z.1 = z.2))
  | ltZ : Op K (fun z : ℤ × ℤ => decide (z.1 < z.2))
  | zero {A} : Op K (fun _ : A => (0 : K))
  | one {A} : Op K (fun _ : A => (1 : K))
  | add : Op K (fun z : K × K => z.1 + z.2)
  | minus : Op K (fun z : K × K => z.1 - z.2)
  | times : Op K (fun z : K × K => z.1 * z.2)
  | zeroTest : Op K (fun x : K => decide (x = 0))
  | eq {X} [DecidableEq X] (_ : Axis X) : Op K (fun z : X × X => decide (z.1 = z.2))
  | read {X B} (_ : Axis X) : Op K (fun z : (X → B) × X => z.1 z.2)
  | check {X} [DecidableEq X] (_ : Axis X) : Op K (fun z : Finset X × X => decide (z.2 ∈ z.1))
  | count {X} (_ : Axis X) : Op K (@Finset.card X)

def Op.work {f : A → B} (p : Op K f) : ℕ :=
  match p with
  | .idOp | .fstOp | .sndOp | .nil | .empty | .src | .bit _ | .neg | .start
  | .inc | .rank | .cast | .zero | .one | .zeroTest | .count _ => 1
  | .present | .l | .r | .enter => 2
  | .both | .any | .plus | .sub | .lt | .eqNat | .addZ | .subZ | .eqZ | .ltZ
  | .add | .minus | .times | @Op.eq _ _ _ _ _ _ | .read _ | @Op.check _ _ _ _ _ _ => 1+1+1
  | .nat | .fin => 1+1+1+1
  | .push | .leave => 1+1+3

inductive Wire (K : Type) [Field K] [DecidableEq K] :
    {A B : Type} → (A → B) → Type 1 where
  | atom {A B} {f : A → B} : Op K f → Wire K f
  | pair {A B C} {f : A → B} {g : A → C} :
      Wire K f → Wire K g → Wire K (fun x => (f x,g x))
  | via {A B C} {f : A → B} {g : B → C} :
      Wire K f → Wire K g → Wire K (fun x => g (f x))
  | branch {A B} {f : A → Bool} {g h : A → B} :
      Wire K f → Wire K g → Wire K h → Wire K (fun x => if f x then g x else h x)
  | opt {A B C} {f : A → Option C} {g : A → B} {h : A × C → B} :
      Wire K f → Wire K g → Wire K h →
      Wire K (fun x => match f x with | none => g x | some y => h (x,y))
  | sum {A B C D} {f : A → C ⊕ D} {g : A × C → B} {h : A × D → B} :
      Wire K f → Wire K g → Wire K h →
      Wire K (fun x => match f x with | .inl y => g (x,y) | .inr y => h (x,y))
  | role {A B C} {f : A → Role C} {g : A → B} {h : A × ℕ → B}
      {i : A × ℕ × Option C → B} :
      Wire K f → Wire K g → Wire K h → Wire K i →
      Wire K (fun x => match f x with
        | .source => g x | .step k => h (x,k) | .out k e => i (x,k,e))

namespace Wire
def time {A B} {f : A → B} (p : Wire K f) (x : A) : ℕ :=
  match p with
  | .atom a => a.work
  | .pair p q => p.time x + q.time x + 2
  | .via (f := v) p q => p.time x + 1 + q.time (v x)
  | .branch (f := v) p q r => p.time x + 1 + if v x then q.time x else r.time x
  | .opt (f := v) p q r => p.time x + 2 +
    match v x with
    | none => q.time x
    | some y => 3+r.time (x,y)
  | .sum (f := v) p q r => p.time x + 2 + 3 +
    match v x with
    | .inl y => q.time (x,y)
    | .inr y => r.time (x,y)
  | .role (f := v) p q r s => p.time x + 2 +
    match v x with
    | .source => q.time x
    | .step k => 3+r.time (x,k)
    | .out k e => 6+s.time (x,k,e)

def cap {A B} {f : A → B} (p : Wire K f) : ℕ :=
  match p with
  | .atom a => a.work
  | .pair p q => p.cap + q.cap + 2
  | .via p q => p.cap + 1 + q.cap
  | .branch p q r => p.cap + 1 + (q.cap+r.cap)
  | .opt p q r | .sum p q r => p.cap + 5 + (q.cap+r.cap)
  | .role p q r s => p.cap + 8 + (q.cap+r.cap+s.cap)

theorem limit {f : A → B} (p : Wire K f) (x : A) : p.time x ≤ p.cap := by
  induction p with
  | atom => exact le_rfl
  | pair p q a b =>
    have := a x; have := b x; simp only [time,cap]; omega
  | via p q a b =>
    simp only [time,cap]; exact Nat.add_le_add (Nat.add_le_add_right (a x) _) (b _)
  | branch p q r a b c =>
    have := a x; have := b x; have := c x
    simp only [time,cap]; split <;> omega
  | opt p q r a b c =>
    have := a x; have := b x
    simp only [time,cap]
    split
    · omega
    rename_i y _
    have := c (x,y)
    change p.time x + 2 + (3 + r.time (x,y)) ≤ _
    omega
  | sum p q r a b c =>
    have := a x
    simp only [time,cap]
    split
    · rename_i y _; have := b (x,y); omega
    rename_i y _; have := c (x,y); omega
  | role p q r s a b c d =>
    have := a x; have := b x
    simp only [time,cap]
    split
    · omega
    · rename_i k _; have := c (x,k)
      change p.time x + 2 + (3 + r.time (x,k)) ≤ _
      omega
    rename_i k e _; have := d (x,k,e)
    change p.time x + 2 + (6 + s.time (x,k,e)) ≤ _
    omega

def run {f : A → B} (p : Wire K f) (x : A) : Result B := ⟨f x,p.time x⟩

end Wire

structure Chip (K : Type) [Field K] [DecidableEq K] (A B : Type) where
  val : A → B
  code : Wire K val

namespace Chip

def run (p : Chip K A B) (x : A) := p.code.run x
def cap (p : Chip K A B) := p.code.cap
theorem value (p : Chip K A B) (x : A) : (p.run x).value = p.val x := rfl
theorem cost (p : Chip K A B) (x : A) : (p.run x).cost ≤ p.cap := p.code.limit x
end Chip
end FastLDMI.Blocking.Emit
