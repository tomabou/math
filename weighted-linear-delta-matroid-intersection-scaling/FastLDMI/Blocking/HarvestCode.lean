import FastLDMI.Blocking.Materialize

/-! Scalar programs for harvesting and selecting the weighted words. -/

namespace FastLDMI.Blocking.Sparse.Step

variable {K A B C : Type} [Field K] [DecidableEq K] {n : ℕ}

def equals (p q : Step K n A ℤ) := (p.before q).both (q.before p)

theorem equals_val (p q : Step K n A ℤ) (a : A) :
    (p.equals q).val a = decide (p.val a = q.val a) := by
  simp [equals,both,before,pair,via,atom,le_antisymm_iff]

def present (p : Step K n A (Option B)) := p.opt (bit false) (bit true)
theorem present_val (p : Step K n A (Option B)) (a : A) :
    p.present.val a = (p.val a).isSome := by
  simp only [present,opt]
  cases p.val a <;> rfl

def fallback (p : Step K n A (Option B)) (q : Step K n A B) := p.opt q snd
theorem fallback_val (p : Step K n A (Option B)) (q : Step K n A B) (a : A) :
    (p.fallback q).val a = (p.val a).getD (q.val a) := by
  simp only [fallback,opt]
  cases p.val a <;> rfl

theorem via_val (p : Step K n A B) (q : Step K n B C) (a : A) :
    (p.via q).val a = q.val (p.val a) := rfl

end FastLDMI.Blocking.Sparse.Step

namespace FastLDMI.Blocking.Layers
open Sparse Sparse.Step MM

abbrev Args (K : Type) (n d : ℕ) :=
  (Fin n → ℤ) × Steps (Fin n) × (Fin n → Word.Short K d) × ℤ

abbrev Pay (K : Type) (n d : ℕ) :=
  Steps (Fin n) × (Fin n → Fin n) × Forest.Mat K n × (Fin n → Word.Short K d)

abbrev Item (K : Type) (n d : ℕ) := Entry (Fin n) (Fin d) K

variable {K : Type} [Field K] [DecidableEq K] {n d : ℕ}

def lowCode : Step K n (Args K n d × Fin n) (Option (Item K n d)) :=
  let level := fst.left.get snd
  let path := fst.right.left.get snd
  let row := fst.right.right.left.get snd
  (level.equals fst.right.right.right).cases
    (path.opt empty (row.up.pair (snd.pair nil)).some) empty

theorem lowValue (a : Args K n d) (i : Fin n) :
    lowCode.val (a,i) = low a.1 a.2.1 a.2.2.1 a.2.2.2 i := by
  simp only [lowCode,Step.cases,Step.opt,equals_val,decide_eq_true_eq,Step.get,left,right,
    via_val,pair,fst,snd,atom,low]
  cases a.2.1 i <;> rfl

theorem lowSize : (lowCode (K := K) (n := n) (d := d)).size ≤ 256 := by
  simp only [lowCode,Step.cases,Step.opt,equals,both,before,Step.get,left,right,
    via,pair,fst,snd,atom,Step.empty,Step.up,Step.nil,Step.some,size,Core.size]
  decide

def payCode : Step K n ((Pay K n d × Label (Fin n)) × Fin n) (Item K n d) :=
  let M := fst.left.right.right.left.get snd
  let v := fst.left.right.right.right
  let p := fst.left.left
  let m := fst.left.right.left
  let x := fst.right.left.left
  let y := fst.right.left.right
  let q := ((M.get x).pair ((v.get y).pair ((M.get y).pair (v.get x)))).via Word.blendCode
  let L := (p.get (m.get snd)).fallback nil
  let T := x.push (y.push fst.right.right.left)
  q.pair (L.pair T)

theorem payValue (a : Pay K n d) (e : Label (Fin n)) (i : Fin n) :
    payCode.val ((a,e),i) = payload a.1 a.2.1 a.2.2.1 a.2.2.2 e i := by
  simp only [payCode,Step.get,left,right,via_val,pair,fst,snd,atom,Word.blendValue,fallback_val]
  rfl

def batchCode : Step K n (Pay K n d × Label (Fin n)) (List (Item K n d)) :=
  let use := (fst.pair snd.left).via payCode
  let rest := snd.right.opt nil (((fst.left.pair snd).via payCode).push nil)
  snd.right.right.opt nil (use.push rest)

theorem batchValue (a : Pay K n d) (e : Label (Fin n)) :
    batchCode.val (a,e) = batch a.1 a.2.1 a.2.2.1 a.2.2.2 e := by
  simp only [batchCode,Step.opt,left,right,via_val,pair,fst,snd,atom,Step.push,payValue,batch]
  rcases e.2.2 with _|⟨i,_|j⟩ <;> rfl

theorem batchSize : (batchCode (K := K) (n := n) (d := d)).size ≤ 2048 := by
  have u := Word.blendSize (K := K) (n := n) (d := d)
  simp only [batchCode,payCode,Step.get,left,right,via,pair,fst,snd,atom,fallback,Step.nil,
    Step.opt,Step.push,size,Core.size] at u ⊢
  omega

end FastLDMI.Blocking.Layers
