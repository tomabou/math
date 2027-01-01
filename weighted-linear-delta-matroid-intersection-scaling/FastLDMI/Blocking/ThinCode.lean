import FastLDMI.Blocking.TrialCode
import FastLDMI.Blocking.Loop
import FastLDMI.Blocking.Timber

/-!
Charged sublist selection, and its application to induced forests.
The context of the row encoder is fixed throughout the scan. Every
accepted item is the original input payload.
-/

namespace FastLDMI.Blocking.Sparse
open Step MM

variable {K A E W : Type} [Field K] [DecidableEq K] {n : ℕ}

abbrev Acc (E K : Type) (n : ℕ) := Batch E (Fin n) K

def withCode (p : Step K n (A × E) (Option (EqTag K n))) :
    Step K n (A × E × Acc E K n) (Acc E K n) :=
  let check := (fst.pair snd.left).via p
  let test := check.opt empty ((snd.right.left.up.pair snd).via offerCode)
  test.opt snd.right (snd.pair (fst.right.left.push fst.right.right.right))

theorem with_value (p : Step K n (A × E) (Option (EqTag K n))) (a : A) (e : E) (x : Acc E K n) :
    (withCode p).val (a,e,x) = receive n (fun y => p.val (a,y)) e x := by
  simp only [withCode,Step.opt,up,Step.left,Step.right,via,pair,fst,snd,empty,push,atom,
    offer_value,receive,request]
  cases p.val (a,e) with
  | none => rfl
  | some t => simp only []; cases offer n x.1 t <;> rfl

theorem with_size (p : Step K n (A × E) (Option (EqTag K n))) :
    (withCode p).size ≤ p.size + 1000 := by
  simp only [withCode,Step.opt,up,Step.left,Step.right,via,pair,fst,snd,empty,push,atom,size,Core.size]
  have h := offer_size (K := K) (n := n)
  omega

def initialCode : Step K n A (Acc E K n) := blankCode.pair nil

def selectRun (p : Step K n (A × E) (Option (EqTag K n))) (a : A) (L : List E) :
    Result (List E) :=
  let z := initialCode.run a
  let b := pass (withCode p) a z.value L
  ⟨b.value.2,z.cost+1+b.cost+1⟩

theorem selectRun_spec (p : Step K n (A × E) (Option (EqTag K n))) (a : A) (L : List E) :
    (selectRun p a L).value = (choose n (fun y => p.val (a,y)) L).2 ∧
    (selectRun p a L).cost ≤ (p.size+1100) * (1+L.length) * fee n := by
  let st : Step K n A (Acc E K n) := initialCode
  obtain ⟨v,c⟩ := pass_spec (withCode p) a (st.run a).value L
  refine ⟨?_,?_⟩
  · change (pass (withCode p) a (st.run a).value L).value.2 = _
    rw [v,st.value]
    simp only [with_value,choose]
    rfl
  · have l := st.cost a
    have z : st.size ≤ 20 := by
      simp only [st,initialCode,blankCode,inc,init,bit,empty,fill,nil,size,via,pair,atom,Core.size]
      decide
    have u := with_size p
    have f := fee_ge n
    have pre : (st.run a).cost ≤ 20 * fee n := l.trans (Nat.mul_le_mul_right _ z)
    have loop : (pass (withCode p) a (st.run a).value L).cost ≤
        (1+(p.size+1001)*L.length)*fee n := by
      apply c.trans
      gcongr
    change (st.run a).cost+1+(pass _ a (st.run a).value L).cost+1 ≤ _
    simp only [add_mul,mul_add,mul_one,one_mul,mul_assoc] at pre loop ⊢
    omega

end FastLDMI.Blocking.Sparse

namespace FastLDMI.Blocking.Forest
open Sparse Sparse.Step MM

variable {K W : Type} [Field K] [DecidableEq K] {n : ℕ}

def encodeCode : Step K n ((Fin n → Bool) × Branch (Fin n) W) (Option (EqTag K n)) :=
  let x := snd.left.left
  let y := snd.left.right
  ((x.pair ((fst.get y).cases one zero)).pair (y.pair ((fst.get x).cases one zero))).some

theorem encode_value (a : Fin n → Bool) (e : Branch (Fin n) W) :
    (encodeCode (K := K)).val (a,e) = encode K a e := rfl

def thinRun (K : Type) [Field K] [DecidableEq K] (a : Fin n → Bool) (L : List (Branch (Fin n) W)) :=
  selectRun (encodeCode (K := K)) a L

theorem thinRun_spec (K : Type) [Field K] [DecidableEq K] (a : Fin n → Bool)
    (L : List (Branch (Fin n) W)) :
    let r := thinRun K a L
    r.value.Sublist L ∧ Covers (fun i => a i) (arcs r.value) (arcs L) ∧
      Induced r.value ∧ r.cost ≤ 1200*(1+L.length)*fee n := by
  obtain ⟨v,c⟩ := selectRun_spec (encodeCode (K := K)) a L
  have q := thin_correct K (N := n) (by simp) a L
  have eq : (thinRun K a L).value = thin K n a L := v
  have b : (encodeCode (K := K) (n := n) (W := W)).size ≤ 100 := by
    simp only [size,encodeCode,Step.cases,Step.some,Step.get,Step.left,Step.right,Step.one,
      Step.zero,via,pair,fst,snd,atom,Core.size]
    decide
  dsimp only
  rw [eq]
  refine ⟨q.1,q.2.1,q.2.2,c.trans ?_⟩
  gcongr
  omega

end FastLDMI.Blocking.Forest
