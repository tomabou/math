import FastLDMI.Replay.Extend
import FastLDMI.Pulse.Steps

/-! # Costed writes during reconstruction

A saved contact reference is the pair of a partition and a single
dense matrix. The decoder is implemented by Arbor.Code.fetch, which
tests component equality before looking up the entry. At the last
layer we materialize the whole contact matrix once.
-/
open Matrix Finset LDMI
namespace FastLDMI.Replay.Code
open Polar Arbor Unroll Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K]

def load (d : Axis V) (m : V → V) (A : Matrix V V K) (i j : V) := do
  let a ← read m i
  let b ← read m j
  let z ← equal d a b
  test z (fun _ => ref 0) fun _ => do
    let r ← read A i
    read r j

theorem load_val (d : Axis V) (m : V → V) (A : Matrix V V K) (i j : V) :
    (load d m A i j).val = marked m A i j := by
  simp only [load,bind_val,Pulse.read,equal,test_val,ref_val,decide_eq_true_eq,marked,of_apply]

theorem load_time (d : Axis V) (m : V → V) (A : Matrix V V K) (i j : V) :
    (load d m A i j).time ≤ 21 := by
  simp only [load,bind_time,Pulse.read,equal,test_time,ref_time]; split <;> decide

/-- The three stored references implement the saved bed. -/
def save (y : Stripe V K) (A : Matrix V V K) : Pulse (Bed V K) := do
  let i ← ref y.m
  let q ← ref y.q
  let t ← Pulse.join i A
  let j ← fst t
  let b ← snd t
  ref ⟨i,q,marked j b⟩

theorem save_lookup (d : Axis V) (y : Stripe V K) (A : Matrix V V K) (i j : V) :
    decoded (save y A).val i j = (load d y.m A i j).val ∧
    decoded (save y A).val i j = decoded ⟨y.m,y.q,A⟩ i j := by
  rw [load_val]
  change decoded (snapshot y A).toBed i j = _ ∧ decoded (snapshot y A).toBed i j = _
  simp [decoded,snapshot,marked]; tauto

def render (d : Axis V) (y : Stripe V K) (A : Matrix V V K) : Pulse (Store V K) := do
  let i ← ref y.m
  let q ← ref y.q
  let t ← ref y.nodes
  let B ← tab d fun a => tab d (load d i A a)
  let s ← ref (Bed.mk i q (Matrix.of B))
  ref ⟨s,t⟩

theorem render_val (d : Axis V) (y : Stripe V K) (A : Matrix V V K) :
    (render d y A).val = snapshot y A := by
  simp only [render,tab_val,bind_val,ref_val,load_val]
  rfl

theorem render_le (d : Axis V) (y : Stripe V K) (A : Matrix V V K) :
    (render d y A).time ≤ 32*(d.len+1)^2 := by
  have w := tab_le d (p:=fun i => tab d (load d y.m A i))
    (fun i => tab_le d (load_time d y.m A i))
  simp only [render,bind_time,ref_time,ref_val]; nlinarith

def retag (d : Axis V) (s : Event V K) (g : Action V K) (y : Stripe V K) :=
  tab d fun i => do
    let c ← ref s.scope
    let b ← bit c i
    test b (fun _ => ref g.hub) fun _ => do
      let m ← ref y.m
      read m i

def prices (d : Axis V) (s : Event V K) (g : Action V K) (y : Stripe V K) :=
  tab d fun i => do
    let r ← ref y.q
    let q ← read r i
    let c ← ref s.scope
    let b ← bit c i
    test b (fun _ => do
      let h ← ref g.hub
      let l ← ref s.len
      let t ← equal d i h
      test t (fun _ => intAdd q l) (fun _ => intSub q l)) (fun _ => ref q)

def record (d : Axis V) (s : Event V K) (g : Action V K) (y : Stripe V K)
    (A : Matrix V V K) := do
  let b ← save y A
  let l ← ref s.len
  let f ← ref g.row
  let h ← ref g.hub
  let t ← ref y.nodes
  let z ← ref (Twig.fork l f b t)
  tab d fun i => do
    let c ← equal d i h
    test c (fun _ => ref z) (fun _ => read t i)

def write (d : Axis V) (s : Event V K) (g : Action V K) (y : Stripe V K)
    (A : Matrix V V K) := do
  let i ← retag d s g y
  let j ← prices d s g y
  let k ← record d s g y A
  ref (Stripe.mk i j k)

theorem write_val (d : Axis V) (s : Event V K) (g : Action V K) (y : Stripe V K)
    (A : Matrix V V K) : (write d s g y A).val = install s g y A := by
  simp only [write,retag,prices,record,tab_val,bind_val,ref_val,Pulse.read,bit,equal,
    test_val,decide_eq_true_eq,intAdd,intSub,install]
  rfl

theorem write_time (d : Axis V) (s : Event V K) (g : Action V K) (y : Stripe V K)
    (A : Matrix V V K) : (write d s g y A).time ≤ 64+80*d.len := by
  have i : (retag d s g y).time ≤ 4+d.len*17 := by
    apply tab_le (n:=13)
    intro a
    simp only [bind_time,ref_time,bit,test_time,Pulse.read]; split <;> decide
  have j : (prices d s g y).time ≤ 4+d.len*32 := by
    apply tab_le (n:=28)
    intro a
    simp only [bind_time,ref_time,bit,test_time,Pulse.read,equal,intAdd,intSub,ite_self]
    split <;> decide
  have k : (record d s g y A).time ≤ 32+d.len*13 := by
    simp only [record,bind_time,ref_time,ref_val]
    have h (t : Twig V K) (a : V) :
        (do let c ← equal d a g.hub
            test c (fun _ => ref t) (fun _ => read y.nodes a)).time ≤ 9 := by
      simp only [bind_time,equal,test_time,ref_time,Pulse.read]; split <;> decide
    have r := tab_le d (h (Twig.fork s.len g.row (save y A).val y.nodes))
    have e : (save y A).time = 16 := rfl
    omega
  simp only [write,bind_time,ref_time]; omega

end
end FastLDMI.Replay.Code

