import FastLDMI.Blocking.Stars

/-! Compiling the choice of shared wires and the scalar linking test. -/

namespace FastLDMI.Blocking.Forest
open Sparse Sparse.Step MM Root

abbrev Tag (n : ℕ) (W : Type) := Note (Fin n) (Fin n) W
abbrev Link (n : ℕ) (W : Type) := Wire (Fin n) (Fin n) W
abbrev Pins (n : ℕ) (W : Type) := Panel (Fin n) (Fin n) W

variable {K W : Type} [Field K] [DecidableEq K] {n : ℕ}

def coreCode : Step K n (Tag n W) (Option (Link n W)) :=
  let orig := fst.pair snd.left
  let success := (fst.right.left.pair snd).pair orig.up.up
  snd.right.opt empty (snd.right.opt empty success.some)

theorem coreValue (e : Tag n W) : (coreCode (K := K)).val e = core? e := by
  simp only [coreCode,fst,snd,pair,via,Step.left,Step.right,Step.opt,Step.empty,Step.some,up,atom,core?]
  cases e.2.2 with
  | none => rfl
  | some p => rcases p with ⟨i,_|j⟩ <;> rfl

def putCode : Step K n ((Unit × Tag n W × Pins n W) × Link n W) (Pins n W) :=
  let w := snd
  let z := fst.right.right
  let t := z.right.set w.right.left.left w.some
  (w.push z.left).pair (t.set w.right.left.right w.some)

def registerCode : Step K n (Unit × Tag n W × Pins n W) (Pins n W) :=
  (snd.left.via coreCode).opt snd.right putCode

theorem registerValue (e : Tag n W) (z : Pins n W) :
    (registerCode (K := K)).val ((),e,z) = register e z := by
  simp only [registerCode,Step.opt,Step.left,Step.right,Step.via,Step.fst,Step.snd,Step.atom,coreValue,register]
  cases core? e <;> rfl

theorem registerSize : (registerCode (K := K) (n := n) (W := W)).size ≤ 200 := by
  simp only [registerCode,coreCode,putCode,Step.opt,Step.left,Step.right,Step.some,Step.empty,
    Step.push,Step.set,via,up,pair,fst,snd,atom,size,Core.size]
  decide

def panelRun (K : Type) [Field K] [DecidableEq K] (S : List (Tag n W)) : Result (Pins n W) :=
  let initial : Step K n Unit (Pins n W) := nil.pair empty.fill
  let r := initial.run ()
  let t := pass (registerCode (K := K)) () r.value S
  ⟨t.value,r.cost+1+t.cost⟩

theorem panelRun_spec (K : Type) [Field K] [DecidableEq K] (S : List (Tag n W)) :
    (panelRun K S).value = panel S ∧ (panelRun K S).cost ≤ 220*(1+S.length)*fee n := by
  let p : Step K n Unit (Pins n W) := nil.pair empty.fill
  obtain ⟨v,c⟩ := pass_spec (registerCode (K := K)) () (p.run ()).value S
  have h := registerSize (K := K) (n := n) (W := W)
  have le := fee_ge n
  have a : (p.run ()).cost ≤ 5*fee n := p.cost ()
  have b : (pass (registerCode (K := K)) () (p.run ()).value S).cost ≤
      (1+201*S.length)*fee n := c.trans (by gcongr; omega)
  constructor
  · change (pass (registerCode (K := K)) () (p.run ()).value S).value = _
    rw [v,p.value]
    simp only [registerValue]
    rfl
  change (p.run ()).cost+1+(pass (registerCode (K := K)) () (p.run ()).value S).cost ≤ _
  simp only [mul_add,mul_one,add_mul,mul_assoc,one_mul] at b ⊢
  omega

def starCode : Step K n ((Mat K n × Link n W) × Fin n × List (Link n W))
    (List (Link n W)) :=
  let w := fst.right
  let b := fst.left
  let i := snd.left
  let d := determinant b i w.left.left w.right.left.left w.right.left.right
  let j := d.zeroTest.cases w.left.right w.left.left
  ((i.pair j).pair w.right).push snd.right

theorem starValue (B : Mat K n) (w : Link n W) (i : Fin n) (L : List (Link n W)) :
    starCode.val ((B,w),i,L) = star B w i :: L := by
  change ((i,if decide (minor B i w.1.1 w.2.1.1 w.2.1.2 = 0) then w.1.2 else w.1.1),w.2) :: L = _
  simp only [decide_eq_true_eq,star,endpoint]

theorem starSize : (starCode (K := K) (n := n) (W := W)).size ≤ 300 := by
  simp only [starCode,determinant,Step.cases,zeroTest,Step.get,Step.left,Step.right,times,minus,
    push,via,pair,fst,snd,atom,size,Core.size]
  decide

end FastLDMI.Blocking.Forest
