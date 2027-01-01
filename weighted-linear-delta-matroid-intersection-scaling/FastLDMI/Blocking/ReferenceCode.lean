import FastLDMI.Blocking.Rejected
import FastLDMI.Blocking.PanelCode

/-!
Instruction blocks for assembling the incidence lists and testing a
single reference. The two residual coordinates of a pivot test are
obtained by eight scalar reads and four scalar products in the case
where both pivots are needed.
-/

namespace FastLDMI.Blocking.Forest
open Root Sparse Sparse.Step MM

abbrev Index (n : ℕ) (W : Type) := Refs (Fin n) (Fin n) W

variable {K W : Type} [Field K] [DecidableEq K] {n : ℕ}

def addCode : Step K n (Cols n × Tag n W × Index n W) (Index n W) :=
  let C := fst
  let e := snd.left
  let u := e.left.left
  let v := e.left.right
  let R := snd.right
  let f := (C.get u).right.list (bit false) (bit true)
  let g := (C.get v).right.list (bit false) (bit true)
  let s := g.cases (R.set u (e.push (R.get u))) R
  ((u.same v).neg.both f).cases (s.set v (e.push (R.get v))) s

theorem addValue (C : Cols n) (e : Tag n W) (T : Index n W) :
    (addCode (K := K)).val (C,e,T) = addRef C e T := by
  simp only [addCode,Step.cases,Step.list,Step.left,Step.right,Step.get,Step.set,Step.same,
    Step.neg,Step.both,Step.bit,Step.push,Step.via,pair,fst,snd,atom,addRef,
    Bool.and_eq_true]
  cases (C e.1.1).2 <;> cases (C e.1.2).2 <;> by_cases u : e.1.1 = e.1.2 <;> simp [u]

theorem addSize : (addCode (K := K) (n := n) (W := W)).size ≤ 300 := by
  simp only [size,addCode,Step.cases,Step.list,Step.left,Step.right,Step.get,Step.set,Step.same,
    Step.neg,Step.both,Step.bit,Step.push,Step.via,pair,fst,snd,atom,Core.size]
  decide

def refsRun (K : Type) [Field K] [DecidableEq K] (C : Cols n) (S : List (Tag n W)) :
    Result (Index n W) :=
  let p : Step K n Unit (Index n W) := nil.fill
  let z := p.run ()
  let t := pass (addCode (K := K)) C z.value S
  ⟨t.value,z.cost+1+t.cost⟩

theorem refsRun_spec (K : Type) [Field K] [DecidableEq K] (C : Cols n) (S : List (Tag n W)) :
    (refsRun K C S).value = refs C S ∧ (refsRun K C S).cost ≤ 310*(1+S.length)*fee n := by
  let p : Step K n Unit (Index n W) := nil.fill
  obtain ⟨v,c⟩ := pass_spec (addCode (K := K)) C (p.run ()).value S
  have h := addSize (K := K) (n := n) (W := W)
  have le := fee_ge n
  have a : (p.run ()).cost ≤ 3*fee n := p.cost ()
  have b : (pass (addCode (K := K)) C (p.run ()).value S).cost ≤
      (1+301*S.length)*fee n := c.trans (by gcongr; omega)
  constructor
  · change (pass (addCode (K := K)) C (p.run ()).value S).value = _
    rw [v,p.value]
    simp only [addValue]
    rfl
  change (p.run ()).cost+1+(pass (addCode (K := K)) C (p.run ()).value S).cost ≤ _
  simp only [mul_add,mul_one,add_mul,mul_assoc,one_mul] at b ⊢
  omega

abbrev Test (K W : Type) (n : ℕ) := (Mat K n × Fin n) × Tag n W

def winCode : Step K n (Test K W n) (Option (Fin n)) :=
  let m := fst.left
  let i := fst.right
  let x := snd.left.left
  let y := snd.left.right
  let u := (determinant m.up i.up snd.left x.up y.up).nz
  let v := (determinant m.up.up i.up.up snd x.up.up y.up.up).nz
  snd.right.right.opt empty
    (u.cases snd.left.some (snd.right.opt empty (v.cases snd.some empty)))

theorem winValue (B : Mat K n) (i : Fin n) (e : Tag n W) :
    winCode.val ((B,i),e) = winner B i e := by
  simp only [winCode,Step.opt,Step.some,Step.empty,Step.cases,nz,zeroTest,neg,determinant_value,
    Step.left,Step.right,Step.via,Step.up,fst,snd,atom,winner,sep,decide_not]
  cases e.2.2 with
  | none => rfl
  | some p => rcases p with ⟨x,_|y⟩ <;> rfl

def possibleCode : Step K n (Test K W n) Bool := winCode.opt (bit false) (bit true)

theorem possibleValue (B : Mat K n) (i : Fin n) (e : Tag n W) :
    possibleCode.val ((B,i),e) = possible B i e := by
  simp only [possibleCode,Step.opt,bit,atom,winValue,possible]
  cases winner B i e <;> rfl

theorem winSize : (winCode (K := K) (n := n) (W := W)).size ≤ 500 := by
  simp only [size,winCode,Step.opt,Step.some,Step.empty,Step.cases,nz,zeroTest,neg,determinant,
    times,minus,Step.get,Step.left,Step.right,Step.via,Step.up,pair,fst,snd,atom,Core.size]
  decide

theorem possibleSize : (possibleCode (K := K) (n := n) (W := W)).size ≤ 503 := by
  have h := winSize (K := K) (n := n) (W := W)
  simp only [possibleCode,Step.opt,bit,size,atom,Core.size] at *
  omega

end FastLDMI.Blocking.Forest
