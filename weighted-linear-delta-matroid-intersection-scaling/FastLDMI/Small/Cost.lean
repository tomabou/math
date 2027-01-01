import FastLDMI.Small.Series

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}

open Hunt.Code Leap Leap.Code

theorem cuts (C : Finset V) (m : V → V) : pairs m C ≤ C.card^2 := by
  have p (i : V) : (∑ j ∈ C, if m i ≠ m j then (1:ℕ) else 0) ≤ C.card := by
    have b := sum_le_sum (s:=C) (f:=fun j => if m i ≠ m j then (1:ℕ) else 0)
      (g:=fun _ => 1) (by intro j e; dsimp only; split <;> decide)
    simpa using b
  simpa [pairs,pow_two] using sum_le_sum (s:=C) (fun i _ => p i)

def extent (v : Axis V) (C : Finset V) := v.len+1+C.card^2

variable [DecidableEq K]

theorem cost_loop (v : Axis V) (z : Scene P C x L) (g : Beam C x.q p f)
    (a : h ∈ C) (k : ℕ) :
    let w := go v C h P.mate k x p f
    w.time ≤ 9+260000*extent v C*w.val.log.length := by
  induction k generalizing x L p f with
  | zero =>
    dsimp only
    rw [(go_zero ..).2]
    exact Nat.le_add_right ..
  | succ k ih =>
    by_cases t : Ready C x p f h
    · obtain ⟨e,d⟩ := go_hit v P.mate k z a t
      dsimp only
      rw [e]
      simpa only [after,List.length_singleton,mul_one] using
        d.trans (by unfold extent; omega : 2600*(v.len+1) ≤ 9+260000*extent v C)
    let j := Grove.Code.run v C h P.mate x p f
    obtain ⟨d,c⟩ := Grove.Code.update z g v h
    have u := ih d.pass.scene d.pass.beam
    obtain ⟨e,y⟩ := go_miss v P.mate k a t
    have b := cuts C x.m
    have m := cuts C j.val.store.m
    dsimp only
    rw [e]
    simp only [enter,List.length_cons,Nat.mul_add,Nat.mul_one]
    unfold j at m
    unfold extent at *
    omega

theorem cost_run (v : Axis V) (z : Scene P C x L) (g : Beam C x.q p f)
    (a : h ∈ C) (l : ℤ) :
    let w := run v C h P.mate l x p f
    w.time ≤ 19+260000*extent v C*w.val.log.length := by
  have := cost_loop v z g a l.toNat
  have := Pulse.toNat_le l
  simp only [Leap.Code.run,Pulse.bind_time,Pulse.bind_val,Pulse.toNat_val]
  omega


end
end FastLDMI.Small
