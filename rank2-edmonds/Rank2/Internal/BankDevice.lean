import Rank2.Internal.BankCost

/-! The original control and arithmetic, with persistent binary
storage on every table wire, including nested ones. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Bank

@[reducible] def Device (A : Wire) (K : Type) : Type := match A with
  | .field => K
  | .fixed I => I
  | .prod A B => Device A K × Device B K
  | .table I A => Array I (Device A K)

variable {K : Type}

def Agrees (N : ℕ) : (A : Wire) → Device A K → A K → Prop
  | .field,x,y => x = y
  | .fixed _,x,y => x = y
  | .prod A B,x,y => Agrees N A x.1 y.1 ∧ Agrees N B x.2 y.2
  | .table I A,x,y => Nat.card I ≤ N ∧ ∀ i, Agrees N A (x.read i).val (y i)

variable [Field K] [DecidableEq K]

def run (h : K → ℕ) : {A B : Wire} → Code A B → Device A K → Run (Device B K)
  | _, _, .arg, a => .pure a
  | _, _, .fst, a => .pure a.1
  | _, _, .snd, a => .pure a.2
  | _, _, .seq p q, a => (run h p a).bind fun b => run h q b
  | _, _, .keep p q, a => (run h p a).bind fun b => run h q (a,b)
  | _, _, .pair p q, a =>
      (run h p a).bind fun b => (run h q a).bind fun c => .pure (b,c)
  | _, _, .lit b, _ =>
      let x : K := if b then 1 else 0
      .step x 1 (h x)
  | _, _, .op o p q, a =>
      (run h p a).bind fun x => (run h q a).bind fun y =>
        let z := o.eval x y
        .step z o.cost (h z)
  | _, _, .isZero p, a =>
      (run h p a).bind fun x => .step (decide (x = 0))
  | _, _, .flag b, _ => .step b
  | _, _, .cond p q r, a =>
      (run h p a).bind fun b =>
        (Run.step ()).bind fun _ => if b then run h q a else run h r a
  | _, _, .number n, _ => .step n
  | _, _, .plus p q, a =>
      (run h p a).bind fun x => (run h q a).bind fun y => .step (x+y)
  | _, _, .minus p q, a =>
      (run h p a).bind fun x => (run h q a).bind fun y => .step (x-y)
  | _, _, .le p q, a =>
      (run h p a).bind fun x => (run h q a).bind fun y => .step (decide (x ≤ y))
  | _, _, @Code.addr _ _ _ i, _ => .step i
  | _, _, .toNat p, a => (run h p a).bind fun x => .step x.val
  | _, _, @Code.bounded _ n p z, a =>
      (run h p a).bind fun i => .step (if hi : i < n then ⟨i,hi⟩ else z) 2
  | _, _, .read p q, a =>
      (run h p a).bind fun x => (run h q a).bind fun i => x.read i
  | _, _, @Code.write _ _ _ _ p q r, a =>
      (run h p a).bind fun x => (run h q a).bind fun i =>
        (run h r a).bind fun z => x.write i z
  | _, _, @Code.tab _ _ _ _ f, a => Array.create fun i => run h (f i) a

end Rank2.Bank
