import GMP.Tour.History.Forward
import GMP.Tour.History.CheckRoute

/-!
# Prefix lookup in either direction

The reverse walk starts at any previously reached date. Removing its
least significant remaining bit always lands at a date divisible by
the next power of two. All accessed directories have already been built.
-/

namespace GMP.Tour.History

open GMP.Cost GMP.Reduction.ArrayCode

def Returns (r : Times) (t x i : ℕ) (z : State) :=
  z.1 ≤ t ∧ 2^i ∣ z.1 ∧ z.2.1 = 2^i ∧ z.2.2 = r z.1 x

def travelCost (bits : ℕ) := 8+3*bits+(bits+1)*(58+12*bits)

variable {L Q bits t u s i x w : ℕ} {r : Times} {a : Store}

theorem binary_less (div : w ∣ s) (odd : ¬ w*2 ∣ s) : w*2 ∣ s-w := by
  obtain ⟨k,rfl⟩ := div
  have par : ¬ 2 ∣ k := fun yes => odd (Nat.mul_dvd_mul_left w yes)
  have even : 2 ∣ k-1 := by omega
  rw [show w*k-w = w*(k-1) by rw [Nat.mul_sub,Nat.mul_one]]
  exact Nat.mul_dvd_mul_left w even

namespace Ready

theorem back (h : Ready L Q bits r t a) (hu : u ≤ t) (hx : x < L)
    (hi : i < bits+1) {z : State} (ok : Returns r u x i z) :
    Returns r u x (i+1) (tick (bits,u,true) a i z).1 ∧
      (tick (bits,u,true) a i z).2 ≤ 56+12*bits := by
  rcases z with ⟨s,w,y⟩
  obtain ⟨before,div,eq,val⟩ := ok
  dsimp only at before div eq val
  subst w y
  by_cases stop : 2^i*2 ∣ s
  · rw [waiting _ _ _ _ _ _ _ stop]
    exact ⟨⟨before,by rw [pow_succ]; exact stop,(pow_succ _ _).symm,rfl⟩,by omega⟩
  have pos : 0 < s := Nat.pos_of_ne_zero (fun eq => stop (eq ▸ dvd_zero _))
  have step := h.read (before.trans hu) pos (show i ≤ bits by omega) div hx true
  rw [returning _ _ _ _ _ _ _ stop]
  refine ⟨⟨(Nat.sub_le _ _).trans before,?_,(pow_succ _ _).symm,step.1⟩,?_⟩
  · rw [pow_succ]
    exact binary_less div stop
  have price := step.2
  simp only [ite_true] at price
  dsimp only
  omega

theorem reverse (h : Ready L Q bits r t a) (hu : u ≤ t) (hx : x < L) :
    let z := loop (bits+1) (tick (bits,u,true) a) (u,1,r u x)
    z.1.2.2 = r 0 x ∧ z.2 ≤ 1+(bits+1)*(56+12*bits+2) := by
  have start : Returns r u x 0 (u,1,r u x) := ⟨le_rfl,one_dvd _,rfl,rfl⟩
  obtain ⟨ok,price⟩ := loop_bound (Returns r u x) start
    (fun _ hi _ => h.back hu hx hi)
  refine ⟨?_,price⟩
  obtain ⟨before,div,_,value⟩ := ok
  have le := before.trans (hu.trans h.dates)
  have base : 0 < 2^bits := by positivity
  have eq : (loop (bits+1) (tick (bits,u,true) a) (u,1,r u x)).1.1 = 0 := by
    by_contra ne
    have big := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) div
    rw [pow_succ] at big
    omega
  rw [value,eq]

theorem travel_forward (h : Ready L Q bits r t a) (hu : u ≤ t) (hx : x < L) :
    let z := travelTo a (bits,u,false) (r 0 x)
    z.1 = r u x ∧ z.2 ≤ travelCost bits := by
  obtain ⟨value,c⟩ := h.forward hu hx
  simp only [travelTo,Cost.bind,Cost.add,doubled_eq,start,branch,ret,Bool.false_eq_true,ite_false]
  refine ⟨value,?_⟩
  rw [show 56+12*bits+2 = 58+12*bits by omega] at c
  unfold travelCost
  omega

theorem travel_backward (h : Ready L Q bits r t a) (hu : u ≤ t) (hx : x < L) :
    let z := travelTo a (bits,u,true) (r u x)
    z.1 = r 0 x ∧ z.2 ≤ travelCost bits := by
  obtain ⟨value,c⟩ := h.reverse hu hx
  simp only [travelTo,Cost.bind,Cost.add,doubled_eq,start,branch,ret,ite_true]
  refine ⟨value,?_⟩
  rw [show 56+12*bits+2 = 58+12*bits by omega] at c
  unfold travelCost
  omega

end Ready
end GMP.Tour.History
