import FastLDMI.Small.Code.Process

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}
variable {b : Bed V K} {v : Axis V}


variable {t : Twig V K}

def identity (v : Axis V) (C : Finset V) (K : Type) [Field K] :=
  slab v v C C fun i j => do
    let a ← equal v i j
    test a (fun _ => ref (1:K)) (fun _ => ref 0)

theorem identity_val (v : Axis V) (C : Finset V) :
    (identity v C K).val = cut C (1 : Matrix V V K) := by
  apply square_val
  intro i _ j _
  simp only [bind_val,equal,test_val,decide_eq_true_eq,ref_val,Matrix.one_apply]

theorem identity_le (v : Axis V) (C : Finset V) (K : Type) [Field K] :
    (identity v C K).time ≤ 210*extent v C := by
  apply square_time (n:=10)
  intro i _ j _
  simp only [bind_time,equal,test_time,ref_time,ite_self]; decide

def zeroes (v : Axis V) (K : Type) [Field K] := do
  let r ← tab v fun _ => ref (0:K)
  let t ← tab v fun _ => ref r
  ref (Matrix.of t)

theorem zeroes_val (v : Axis V) : (zeroes v K).val = (0 : Matrix V V K) := rfl

theorem zeroes_le (v : Axis V) (K : Type) [Field K] :
    (zeroes v K).time ≤ 12*(v.len+1) := by
  apply le_trans (block (tab_le v (p:=fun _ => ref (0:K)) (n:=1) (fun _ => le_rfl)) fun a =>
    block (tab_le v (p:=fun _ => ref a) (n:=1) (fun _ => le_rfl)) fun _ => le_refl 1)
  omega

def idle (v : Axis V) (C : Finset V) (h : V) (q : V → ℤ) (t : Twig V K) := do
  let L ← identity v C K
  let m ← tab v fun _ => ref h
  let a ← tab v fun _ => ref t
  let B ← zeroes v K
  let x ← Grove.Code.assemble m q B a
  let z ← ref (Story.quiet : Story V K)
  ref (Answer.mk x L z)

theorem idle_val (v : Axis V) (C : Finset V) (h : V) (q : V → ℤ) (t : Twig V K) :
    (idle v C h q t).val = rest C h q t := by
  simp only [idle,bind_val,identity_val,tab_val,ref_val,zeroes_val,Grove.Code.assemble_val]; rfl

theorem idle_le (v : Axis V) (C : Finset V) (h : V) (q : V → ℤ) (t : Twig V K) :
    (idle v C h q t).time ≤ 260*extent v C := by
  have := identity_le v C K
  have := tab_le v (p:=fun _ => ref h) (n:=1) (fun _ => le_rfl)
  have := tab_le v (p:=fun _ => ref t) (n:=1) (fun _ => le_rfl)
  have := zeroes_le v K
  simp only [idle,bind_time,Grove.Code.assemble_time,ref_time]
  unfold extent at *; omega

def addPay (v : Axis V) (q a b : V → ℤ) := tab v fun i => do
  let x ← read q i
  let y ← read a i
  let z ← read b i
  let d ← intSub z y
  intAdd x d

theorem addPay_val (v : Axis V) (q a b : V → ℤ) :
    (addPay v q a b).val = raised q a b := rfl

theorem addPay_le (v : Axis V) (q a b : V → ℤ) :
    (addPay v q a b).time ≤ 4+v.len*(19+4) := tab_le (n:=19) _ (fun _ => le_rfl)

def pair (v : Axis V) (C : Finset V) (h : V) (q a b : V → ℤ) (t : Twig V K) := do
  let q' ← addPay v q a b
  idle v C h q' t

theorem pair_le (v : Axis V) (C : Finset V) (h : V) (q a b : V → ℤ) (t : Twig V K) :
    (pair v C h q a b t).time ≤ 300*extent v C := by
  apply le_trans (block (addPay_le ..) fun y => idle_le v C h y t)
  unfold extent; omega

theorem pair_val (v : Axis V) (C : Finset V) (h : V) (q a b : V → ℤ) (t : Twig V K) :
    (pair v C h q a b t).val = rest C h (raised q a b) t := by
  rw [pair,bind_val,addPay_val,idle_val]


end
end FastLDMI.Small.Code
