import FastLDMI.Unroll.Search

/-! # Snapshot access and array writes for a branch -/
open Matrix Finset LDMI
namespace FastLDMI.Unroll
open Arbor Pulse
noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K]

def choose (d : Axis V) (s : Finset V) (low high : V → A) :=
  tab d fun i => do
    let u ← bit s i
    test u (fun _ => read low i) (fun _ => read high i)

theorem choose_val (d : Axis V) (s : Finset V) (low high : V → A) :
    (choose d s low high).val = fun i => if i ∈ s then low i else high i := by
  simp only [choose,tab_val,bind_val,bit,test_val,decide_eq_true_eq,Pulse.read]

theorem choose_time (d : Axis V) (s : Finset V) (low high : V → A) :
    (choose d s low high).time ≤ 4+d.len*13 := by
  apply tab_le (n:=9)
  intro i; simp [bind_time,test_time,Pulse.read,bit]

def scopeMask (d : Axis V) (m : V → V) (h : V) :=
  mask d fun i => do
    let r ← read m i
    equal d r h

theorem scope_time (d : Axis V) (m : V → V) (h : V) :
    (scopeMask d m h).time ≤ 4+d.len*11 := by
  exact mask_le d (n:=7) (fun _ => le_rfl)

def saveRow (d : Axis V) (s : Finset V) (f : V → K) :=
  tab d fun i => do
    let u ← bit s i
    test u (fun _ => read f i) (fun _ => ref 0)

theorem save_time (d : Axis V) (s : Finset V) (f : V → K) :
    (saveRow d s f).time ≤ 4+d.len*13 := by
  apply tab_le (n:=9)
  intro i; simp only [bind_time,test_time,Pulse.read,bit,ref_time]
  split <;> decide

def pop (d : Axis V) (x : Stripe V K) (z : Candidate V K) :=
  do
  let h ← fst z
  let p ← snd z
  let l ← fst p
  let t ← snd p
  let f ← fst t
  let u ← snd t
  let b ← fst u
  let a ← snd u
  let m ← ref x.m
  let r ← ref x.q
  let v ← ref x.nodes
  let m' ← ref b.m
  let r' ← ref b.q
  let s ← scopeMask d m h
  let i ← choose d s m' m
  let j ← choose d s r' r
  let k ← choose d s a v
  let g ← saveRow d s f
  let y ← ref (Stripe.mk i j k)
  let e ← ref (Event.mk s h g l b)
  Pulse.join y e

theorem pop_time (d : Axis V) (x : Stripe V K) (z : Candidate V K) :
    (pop d x z).time ≤ 96+d.len*64 := by
  rcases z with ⟨h,l,f,b,a⟩
  let s := (scopeMask d x.m h).val
  have u := scope_time d x.m h
  have i := choose_time d s b.m x.m
  have j := choose_time d s b.q x.q
  have k := choose_time d s a x.nodes
  have g := save_time d s f
  simp only [pop,bind_time,fst,snd,ref_val,ref_time,Pulse.join]
  unfold s at *
  omega

variable [Fintype V]

omit [Field K] in
theorem scope_val (d : Axis V) (x : Stripe V K) (h : V) :
    (scopeMask d x.m h).val = covers x h := by
  ext i; simp [scopeMask,mask_val,Axis.mem_bits,Pulse.read,equal,covers]

omit [Field K] in
@[simp] theorem mem_covers (x : Stripe V K) (h i : V) :
    i ∈ covers x h ↔ x.m i = h := by simp [covers]

theorem pop_val (d : Axis V) (x : Stripe V K) (h : V) (l : ℤ) (f : V → K)
    (b : Bed V K) (a : V → Twig V K) :
    (pop d x (h,l,f,b,a)).val = (opening x h b a,emit x h l f b) := by
  simp only [pop,bind_val,fst,snd,ref_val,Pulse.join,scope_val,choose_val,
    saveRow,tab_val,bit,test_val,decide_eq_true_eq,Pulse.read,mem_covers,emit,opening]

end
end FastLDMI.Unroll
