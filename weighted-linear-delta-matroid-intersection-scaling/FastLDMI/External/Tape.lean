import FastLDMI.External.Dense

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.External
open Arbor Polar Isle Unroll Small Shear Batched Pulse Small.Code
noncomputable section
variable {V K W U : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {C D : Finset V} {P Q : Input V K} {h i j : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {r s : List (Event V K)}
  {t n B c k β : ℕ} {e : U → V} {φ : Finset V → Bool} {m : V → V}
  {A : Matrix V W K} {E F H : Matrix W V K} {b : Bool}
  {v : Axis V} {w : Axis W} {G : MM.Kernels} {p : Packet V W K}
  {o : W → V → Pulse K}

def prepare (v : Axis V) (C : Finset V) (x : Store V K) := do
  let m ← ref x.m
  let q ← ref x.q
  let b ← ref x.nodes
  let y ← tab v fun i => do
    let p ← bit C i
    test p (fun _ => read m i) (fun _ => ref i)
  let z ← tab v fun i => do
    let p ← bit C i
    test p (fun _ => read b i) (fun _ => ref Twig.point)
  ref (Stripe.mk y q z)

theorem prepare_val (v : Axis V) (C : Finset V) (x : Store V K) :
    (prepare v C x).val = stripe (expand C x) := by
  simp only [prepare,bind_val,ref_val,tab_val,test_val,bit,Pulse.read,decide_eq_true_eq,
    stripe,expand,pad]
  rfl

theorem prepare_le (v : Axis V) (C : Finset V) (x : Store V K) :
    (prepare v C x).time ≤ 20+26*v.len := by
  have a {α : Type} (f : V → α) (g : V → α) :
      (tab v fun i => do
        let p ← bit C i
        test p (fun _ => read f i) (fun _ => ref (g i))).time ≤ 4+v.len*(9+4) := by
    apply tab_le
    intro i
    simp only [bind_time,test_time,bit,Pulse.read,ref_time]
    split <;> decide
  simp only [prepare,bind_time,ref_val,ref_time]
  have t := a x.m id
  have y := a x.nodes (fun _ => Twig.point)
  simp only [id_eq] at t
  omega

def tape (v : Axis V) (C : Finset V) (a : ℕ) (x : Store V K) := do
  let e ← prepare v C x
  let p ← Unroll.extract v a e []
  snd p

theorem tape_ok (u : Rate v w G K C D n β) (e : Alt P.mat)
    (f : Forest P (inside C) x L) (c : ℕ) :
    (tape v C C.card x).Ensures (Shade.Run P C x L) (750*unit c β n C D) := by
  constructor
  · rw [tape,bind_val,prepare_val,bind_val];exact Shade.run v e f
  simp only [tape,bind_time,snd,prepare_val]
  have g := prepare_le v C x
  have y := extract_time v C.card (stripe (expand C x)) []
  apply le_trans _ (Nat.mul_le_mul_left 750 (u.data c))
  have a := u.size.positive
  have p := u.size.ground
  have t := u.size.nontrivial
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right g _) (Nat.add_le_add_right
    (Nat.add_le_add_right y _) _))
  clear g y
  nlinarith only [Nat.mul_le_mul_right C.card p,t,p,a]


end
end FastLDMI.External
