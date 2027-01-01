import FastLDMI.Shear.Guard

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}
open Pulse
variable [DecidableEq K]
open Small.Code
variable {p : Packet V W K}

def news (v : Axis V) (l : List V) (D : Finset V) (t : ℕ) (o : Event V K) := do
  let F ← ref o.scope
  let f ← ref o.row
  let a ← disjoint l D F
  let b ← neg a
  let k ← countOn v F fun i => do
    let z ← read f i
    let u ← fzero z
    neg u
  let q ← lt t k
  both b q

theorem news_val (v : Axis V) (d : D ⊆ C) (t : ℕ) (o : Event V K) :
    (news v (listing v C) D t o).val = heavy D t o := by
  apply Bool.eq_iff_iff.mpr
  simp only [news,bind_val,ref_val,countOn_val,both_val,neg_val,disjoint_val d,Pulse.read,
    fzero,decide_eq_true_eq,Pulse.lt,heavy,Armed.ink]

theorem news_le (v : Axis V) (C D : Finset V) (t : ℕ) (o : Event V K) :
    (news v (listing v C) D t o).time ≤ 100*extent v C := by
  have u := countOn_le v o.scope (n:=10) (f:=fun i => do
    let z ← read o.row i
    let u ← fzero z
    neg u) (fun i => by simp [bind_time,Pulse.read,fzero,Pulse.neg,test_time])
  have z := disjoint_le (listing v C) D o.scope
  rw [len] at z
  simp only [news,bind_time,ref_val,ref_time,Pulse.neg,Pulse.both,test_time,ite_self,Pulse.lt]
  simp only [Pulse.neg] at u
  unfold extent
  have : C.card ≤ C.card^2 := Nat.le_self_pow (by decide) C.card
  omega

def first (v : Axis V) (C : Finset V) (A : Matrix V W K) := do
  let M ← slab v v C C fun i j => do
    let e ← equal v i j
    test e (fun _ => ref (1:K)) (fun _ => ref 0)
  let l ← ref ([]: List (Term V W K))
  let z ← Pulse.join l M
  Pulse.join A z

theorem first_val (v : Axis V) (C : Finset V) (A : Matrix V W K) :
    (first v C A).val = (A,[],cut C 1) := by
  simp only [first,bind_val,ref_val,Pulse.join]
  congr 2
  apply square_val
  intro i _ j _
  simp only [bind_val,equal,test_val,decide_eq_true_eq,ref_val,one_apply]

theorem first_le (v : Axis V) (C : Finset V) (A : Matrix V W K) :
    (first v C A).time ≤ 230*extent v C := by
  simp only [first,bind_time,Pulse.join,ref_time]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (square_time (n:=7) _ _ (fun i _ j _ => by simp [bind_time,equal,test_time])) _) _)
  unfold extent; omega


end
end FastLDMI.Shear
