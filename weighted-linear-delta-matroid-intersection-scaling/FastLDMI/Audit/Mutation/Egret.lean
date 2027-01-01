import FastLDMI.Egret.Values

/-! # Writing heavy-search output directly into arbitrary scratch storage -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Audit.Mutation
open Global.Finder Arms Polar Reef Crag Ibis Pulse
noncomputable section
set_option maxHeartbeats 130000
set_option synthInstance.maxSize 1800


namespace Scratch

theorem scatter_time {U X Y : Type} [DecidableEq U] (L : List X) (a b : U → Y)
    (p : X → Pulse (Option (U × Y))) :
    (Heron.Write.applyAll L a p).time = (Heron.Write.applyAll L b p).time := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    unfold Heron.Write.applyAll at *
    rw [roll,roll]
    simp only [ih]
    cases e : (p i).val <;> rfl

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {L : Ledger U V K} {k : U} {A J : List U} {tag : Ink U V K → U} {n : ℕ}

/-- No initialization or clearing of the unused positions. -/
def output (old : U → K) (A : List U) (y : List K) (k : U) (d : K) := do
  let a ← Egret.zip A y
  let z ← Heron.Write.applyAll a old fun x => ref (some x)
  Pulse.put z k d

omit [Fintype U] in
theorem output_time (old : U → K) (A : List U) (y : List K) (k : U) (d : K) :
    (output old A y k d).time = (Egret.output A y k d).time := by
  simp only [output,Egret.output,bind_time,Pulse.put]
  rw [scatter_time _ old (0 : U → K)]

variable [DecidableEq K]

/-- Exactly the addresses read in the first component of `Values`. -/
theorem output_at (τ : Labels k L.entries J tag) (align : (special L.entries).map tag = A)
    (old x : U → K) (d : K) :
    let z := (output old A ((special L.entries).map (act x)) k d).val
    z k = d ∧ ∀ e ∈ special L.entries, z (tag e) = act x e := by
  simp only [output,bind_val,Egret.zip_val,←align,Egret.zip_map,Pulse.put,
    Function.update_self,true_and]
  intro e m
  rw [Function.update_of_ne (Labels.available (b:=τ) (List.mem_of_mem_filter m))]
  refine Heron.Write.set _ ⟨_,List.mem_map_of_mem m,rfl⟩ ?_
  rintro ⟨i,y⟩ b v w
  obtain ⟨z,t,r⟩ := List.mem_map.mp b
  cases r
  simp only [ref_val,Option.some.injEq,Prod.mk.injEq] at w
  rw [← w.2,Labels.inject (b:=τ) (List.mem_of_mem_filter t) (List.mem_of_mem_filter m) w.1]

def evaluate (old : U → K) (send : Egret.Send U K) (k p : U) (f : U → K)
    (A : List U) (x : U → K) := do
  let e ← Pulse.read x p
  let a ← Pulse.read f p
  let b ← finv a
  let d ← fmul e b
  let r ← send x
  let Y ← Pulse.fst r
  let S ← Pulse.snd r
  let y ← output old A Y k d
  Pulse.join y S

omit [Fintype U] in
theorem evaluate_time (old : U → K) (send : Egret.Send U K) (k p : U) (f : U → K)
    (A : List U) (x : U → K) :
    (evaluate old send k p f A x).time = (Egret.evaluate send k p f A x).time := by
  simp only [evaluate,Egret.evaluate,bind_time,Pulse.join,output_time]

/-- The full client contract, including the bound on the same execution. -/
theorem evaluate_ok {send : Egret.Send U K} (fast : Egret.Fast L send n)
    (τ : Labels k L.entries J tag) (align : (special L.entries).map tag = A)
    (old : U → K) (p : U) (f x : U → K) :
    (evaluate old send k p f A x).Ensures (Values k p f L tag x)
      (44+n+A.length*41) := by
  obtain ⟨a,b⟩ := (fast x).1
  constructor
  · simp only [evaluate,bind_val,Pulse.read,fmul,Pulse.fst,Pulse.snd,Pulse.join,a,finv_val,
      ← div_eq_mul_inv]
    have v := output_at τ align old x (x p/f p)
    exact ⟨v.1,v.2,b⟩
  rw [evaluate_time]
  exact Egret.evaluate_time (fast:=fast) _ _ _ _ _

end Scratch

end
end FastLDMI.Audit.Mutation
