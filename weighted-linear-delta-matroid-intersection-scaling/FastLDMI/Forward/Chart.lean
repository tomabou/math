import FastLDMI.Forward.Pivot
import FastLDMI.Distance.Execute

/-! # Physical swap mask and chart fields -/
open Matrix Finset LDMI Sum
namespace FastLDMI.Forward
open Arbor Pulse Distance
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I]

def selectedAxis (t : Finset T) (d : Finset I) (i : Axes T I) :=
  view i (bit t) fun j => view j (bit d) (bit d)

def selectedAxes (v : Axis (Axes T I)) (t : Finset T) (d : Finset I) :=
  mask v (selectedAxis t d)

theorem selected_val (v : Axis (Axes T I)) (t : Finset T) (d : Finset I) :
    (selectedAxes v t d).val = axes t d := by
  ext i
  rcases i with _|(_|_) <;> simp [selectedAxes,selectedAxis,mask_val,view,bit]

theorem selected_time (v : Axis (Axes T I)) (t : Finset T) (d : Finset I) :
    (selectedAxes v t d).time ≤ 4+v.len*13 := by
  apply mask_le (n:=9)
  rintro (i|i|i) <;> simp only [selectedAxis,view,Sum.elim_inl,Sum.elim_inr,bit] <;> decide

def keep (v : Axis T) (U t : Finset T) :=
  mask v fun i => do
    let b ← bit t i
    test b (fun _ => ref false) (fun _ => bit U i)

def price (v : Axis T) (t : Finset T) (p : T → ℤ) :=
  tab v fun i => do
    let b ← bit t i
    test b (fun _ => ref 0) (fun _ => read p i)

def transfer (v : Axis I) (d : Finset I) (f : I → ℤ) (a : ℕ) :=
  tab v fun i => do
    let e ← read f i
    let b ← bit d i
    test b (fun _ => intSub a e) (fun _ => ref e)

def update (v : Axis T) (w : Axis I) (S : Chart T I K) (A : LDMI.Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) (a : ℕ) := do
  let U ← ref S.live
  let P ← ref S.price
  let F ← ref S.fee
  let b ← keep v U t
  let p ← price v t P
  let f ← transfer w d F a
  ref (Chart.mk A b f p)

omit [DecidableEq I] in
theorem keep_val (v : Axis T) (U t : Finset T) : (keep v U t).val = U \ t := by
  ext i
  by_cases h : i ∈ t <;> simp [keep,mask_val,bit,test_val,h]

omit [DecidableEq T] in
theorem transfer_val (v : Axis I) (d : Finset I) (f : I → ℤ) (a : ℕ) :
    (transfer v d f a).val = fun i => change d f i + if i ∈ d then (a : ℤ) else 0 := by
  ext i
  by_cases h : i ∈ d <;> simp [transfer,tab_val,bit,Pulse.read,test_val,intSub,h,change]
  omega

theorem update_val (v : Axis T) (w : Axis I) (S : Chart T I K) (A : LDMI.Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) (a : ℕ) :
    (update v w S A t d a).val = S.forward A t d a := by
  simp only [update,bind_val,ref_val,keep_val,transfer_val,price,tab_val,Pulse.read,bit,
    test_val,decide_eq_true_eq]
  rfl

theorem update_time (v : Axis T) (w : Axis I) (S : Chart T I K) (A : LDMI.Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) (a : ℕ) :
    (update v w S A t d a).time ≤ 26+26*v.len+17*w.len := by
  have h : (keep v S.live t).time ≤ 4+v.len*13 := by
    apply mask_le (n:=9)
    intro i; simp only [bind_time,bit,test_time,ref_time]; split <;> decide
  have k : (price v t S.price).time ≤ 4+v.len*13 := by
    apply tab_le (n:=9)
    intro i; simp only [bind_time,bit,test_time,ref_time,Pulse.read]; split <;> decide
  have u : (transfer w d S.fee a).time ≤ 4+w.len*17 := by
    apply tab_le (n:=13)
    intro i; simp only [bind_time,bit,test_time,ref_time,Pulse.read,intSub]; split <;> decide
  simp only [update,bind_time,ref_val,ref_time]
  omega

end
end FastLDMI.Forward
