import FastLDMI.Blocking.Word

/-! Compiled two-word contact and output kernels. -/

namespace FastLDMI.Blocking.Word
open Sparse Sparse.Step

abbrev Short (K : Type) (n : ℕ) := Word (Fin n) K
abbrev Mix (K : Type) (n : ℕ) := K × Short K n × K × Short K n
abbrev Arg (K : Type) (n : ℕ) := Forest.Mat K n × Short K n × Short K n

variable {K E : Type} [Field K] [DecidableEq K] {n d : ℕ}

def singleCode (x : Step K n E (Fin n)) (a : Step K n E K) : Step K n E (Short K n) :=
  ((x.pair a).pair (x.pair zero)).some

def scaleCode (a : Step K n E K) (v : Step K n E (Short K d)) : Step K n E (Short K d) :=
  v.opt empty (((snd.left.left.pair (a.up.times snd.left.right)).pair
    (snd.right.left.pair (a.up.times snd.right.right))).some)

theorem scaleValue (a : Step K n E K) (v : Step K n E (Short K d)) (z : E) :
    (scaleCode a v).val z = scale (a.val z) (v.val z) := by
  simp only [scaleCode,Step.opt,empty,atom,scale]
  cases v.val z <;> rfl

def blendCode : Step K n (Mix K d) (Short K d) :=
  let a := fst
  let v := snd.left
  let b := snd.right.left
  let w := snd.right.right
  let u := fst.right.left.left.pair (a.up.up.times fst.right.left.right)
  let t := snd.left.left.pair (b.up.up.times snd.left.right)
  v.opt (scaleCode (zero.minus b) w)
    (w.up.opt (scaleCode a.up v.up) (u.pair t).some)

theorem blendValue (a b : K) (v w : Short K d) :
    (blendCode (n := n)).val (a,v,b,w) = blend a v b w := by
  simp only [blendCode,Step.opt,scaleValue,Step.up,Step.left,Step.right,Step.minus,
    via,pair,fst,snd,atom,Step.zero,zero_sub]
  cases v <;> cases w <;> rfl

theorem blendSize : (blendCode (K := K) (n := n) (d := d)).size ≤ 400 := by
  simp only [size,blendCode,scaleCode,Step.opt,Step.empty,Step.some,Step.left,Step.right,Step.zero,
    Step.minus,Step.times,Step.up,via,pair,fst,snd,atom,Core.size]
  decide

def entryCode (M : Step K n E (Forest.Mat K n)) (x : Step K n E (Fin n))
    (q : Step K n E (EqTag K n)) : Step K n E K :=
  let row := M.get x
  ((row.get q.left.left).times q.left.right).minus ((row.get q.right.left).times q.right.right)

def contactCode : Step K n (Arg K n) K :=
  let M := fst.up.up
  let p := fst.right
  let x := p.left.right.times (entryCode M p.left.left snd)
  let y := p.right.right.times (entryCode M p.right.left snd)
  snd.left.opt zero (snd.right.up.opt zero (x.minus y))

theorem contactValue (M : Forest.Mat K n) (v w : Short K n) :
    contactCode.val (M,v,w) = kernel M v w := by
  cases v <;> cases w <;> rfl

theorem contactSize : (contactCode (K := K) (n := n)).size ≤ 500 := by
  simp only [size,contactCode,entryCode,Step.opt,Step.left,Step.right,Step.zero,Step.get,
    Step.minus,Step.times,Step.up,via,pair,fst,snd,atom,Core.size]
  decide

end FastLDMI.Blocking.Word
