import FastLDMI.Blocking.Step

/-!
Closed instruction blocks for reducing and testing one two-sparse
equation. The code depends on the field operations and the size of the
given index range. There are no coefficient tables or row predicates
supplied by an oracle.
-/

namespace FastLDMI.Blocking.Sparse
open Step

variable {K A E : Type} [Field K] [DecidableEq K] {n : ℕ}

abbrev D (K : Type) (n : ℕ) := Store (Fin n) K
abbrev EqTag (K : Type) (n : ℕ) := Equation (Fin n) K

def blankCode : Step K n A (D K n) :=
  (init.inc.pair ((bit false).pair empty)).fill

def pinCode (T : Step K n A (D K n)) (i : Step K n A (Fin n)) :=
  T.set i ((T.get i).left.pair ((bit true).pair empty))

def linkCode (T : Step K n A (D K n)) (i j : Step K n A (Fin n)) (a : Step K n A K) :=
  let s := (T.get i).left
  let t := (T.get j).left
  let u := T.set i (s.pair ((bit false).pair (j.pair a).some))
  u.set j ((t.add s).pair ((bit false).pair empty))

def reduceCode : Step K n (D K n × EqTag K n) (EqTag K n) :=
  let T : Step K n (D K n × EqTag K n) (D K n) := fst
  let u : Step K n (D K n × EqTag K n) (EqTag K n) := snd
  let x := T.locate u.left.left
  let y := T.locate u.right.left
  (x.left.pair (u.left.right.times x.right)).pair (y.left.pair (u.right.right.times y.right))

def trialCode : Step K n (D K n × EqTag K n) (Option (D K n)) :=
  let T : Step K n (D K n × EqTag K n) (D K n) := fst
  let u : Step K n (D K n × EqTag K n) (EqTag K n) := snd
  let r := u.left.left
  let s := u.right.left
  let a := u.left.right
  let b := u.right.right
  let pr := (pinCode T r).some
  let ps := (pinCode T s).some
  let join := ((T.get r).left.le (T.get s).left).cases
    (linkCode T r s (b.divide a)).some (linkCode T s r (a.divide b)).some
  (r.same s).cases ((a.equal b).cases empty pr)
    (a.zeroTest.cases (b.zeroTest.cases empty ps) (b.zeroTest.cases pr join))

def offerCode : Step K n (D K n × EqTag K n) (Option (D K n)) :=
  (fst.pair reduceCode).via trialCode

def receiveCode (p : Step K n E (Option (EqTag K n))) :
    Step K n (E × Batch E (Fin n) K) (Batch E (Fin n) K) :=
  let test := p.up.opt empty ((snd.left.up.pair snd).via offerCode)
  test.opt snd (snd.pair (fst.left.push fst.right.right))

theorem blank_value (x : A) : (blankCode (K := K) (n := n)).val x = blank := rfl

theorem reduce_value (T : D K n) (e : EqTag K n) : reduceCode.val (T,e) = reduce n T e := rfl

theorem trial_value (T : D K n) (e : EqTag K n) : trialCode.val (T,e) = trial T e := by
  change (if decide (e.1.1 = e.2.1) then
    if decide (e.1.2-e.2.2 = 0) then none else Option.some (pin T e.1.1)
    else if decide (e.1.2 = 0) then
      if decide (e.2.2 = 0) then none else Option.some (pin T e.2.1)
    else if decide (e.2.2 = 0) then Option.some (pin T e.1.1)
    else if decide ((T e.1.1).1 ≤ (T e.2.1).1) then
      Option.some (attach T e.1.1 e.2.1 (e.2.2/e.1.2))
    else Option.some (attach T e.2.1 e.1.1 (e.1.2/e.2.2))) = _
  simp only [decide_eq_true_eq,sub_eq_zero,trial]

theorem offer_value (T : D K n) (e : EqTag K n) : offerCode.val (T,e) = offer n T e :=
  trial_value _ _

theorem receive_value (p : Step K n E (Option (EqTag K n))) (e : E) (x : Batch E (Fin n) K) :
    (receiveCode p).val (e,x) = receive n p.val e x := by
  simp only [receiveCode,Step.opt,up,Step.left,Step.right,via,pair,fst,snd,empty,push,atom,
    offer_value,receive,request]
  cases p.val e with
  | none => rfl
  | some t => simp only []; cases offer n x.1 t <;> rfl

theorem offer_size : (offerCode (K := K) (n := n)).code.size ≤ 900 := by
  simp only [offerCode,reduceCode,trialCode,pinCode,linkCode,Step.cases,zeroTest,Step.equal,
    minus,divide,Step.get,Step.set,Step.le,Step.same,Step.bit,Step.some,Step.locate,Step.times,add,
    Step.left,Step.right,via,pair,fst,snd,empty,atom,Core.size]
  decide

set_option maxRecDepth 8000 in
theorem receive_size (p : Step K n E (Option (EqTag K n))) :
    (receiveCode p).size ≤ p.size + 1000 := by
  simp only [receiveCode,Step.opt,up,Step.left,Step.right,via,pair,fst,snd,empty,push,atom,size,Core.size]
  have h := offer_size (K := K) (n := n)
  omega

end FastLDMI.Blocking.Sparse
