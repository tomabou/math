import GMP.Tour.History.Route

/-!
# The descending binary decomposition of a prefix
-/

namespace GMP.Tour.History

open GMP.Cost GMP.Reduction.ArrayCode

structure Ready (L Q bits : ℕ) (r : Times) (t : ℕ) (a : Store) : Prop where
  valid : Valid L Q bits r t a
  dates : t ≤ 2^bits
  space : t*Q ≤ 2^bits
  bound : ∀ s ≤ t, ∀ x < L, r s x < L

def Proceeds (bits : ℕ) (r : Times) (t x i : ℕ) (z : State) :=
  let w := 2^(bits+1-i)
  z.1 ≤ t ∧ w ∣ z.1 ∧ t < z.1+w ∧ z.2.1 = w/2 ∧ z.2.2 = r z.1 x

variable {L Q bits t u s i x : ℕ} {r : Times} {a : Store}

namespace Ready

theorem read (h : Ready L Q bits r t a) (endBy : s ≤ t) (pos : 0 < s)
    (hi : i ≤ bits) (div : 2^i ∣ s) (hx : x < L) (rev : Bool) :
    let z := cross a (slot bits s i) bits rev (if rev then r s x else r (s-2^i) x)
    z.1 = (if rev then r (s-2^i) x else r s x) ∧ z.2 ≤ 35+12*bits := by
  have lt : slot bits s i < a.size := by rw [h.valid.size]; exact slot_lt pos endBy hi
  obtain ⟨m,fit⟩ := h.valid.done s pos endBy i hi div
  have width := (Nat.le_of_dvd pos div).trans endBy
  have small := fit.trans ((Nat.mul_le_mul_right Q width).trans h.space)
  exact cross_spec lt m small hx (h.bound _ (by omega) x hx) rev

theorem go (h : Ready L Q bits r t a) (hu : u ≤ t) (hx : x < L)
    (hi : i < bits+1) {z : State} (ok : Proceeds bits r u x i z) :
    Proceeds bits r u x (i+1) (tick (bits,u,false) a i z).1 ∧
      (tick (bits,u,false) a i z).2 ≤ 56+12*bits := by
  rcases z with ⟨s,w,y⟩
  have eq : 2^(bits+1-i) = 2^(bits-i)*2 := by
    rw [show bits+1-i = bits-i+1 by omega,pow_succ]
  simp only [Proceeds,eq,Nat.mul_div_cancel _ (by decide : 0 < 2)] at ok
  obtain ⟨before,div,close,rfl,rfl⟩ := ok
  have half : 2^(bits-i) ∣ s := (dvd_mul_right _ 2).trans div
  have width : 0 < 2^(bits-i) := by positivity
  have next : bits+1-(i+1) = bits-i := by omega
  by_cases go : s+2^(bits-i) ≤ u
  · have aligned := dvd_add half (dvd_refl _)
    have step := h.read (go.trans hu) (by omega) (show bits-i ≤ bits by omega) aligned hx false
    simp only [Bool.false_eq_true,ite_false,Nat.add_sub_cancel] at step
    rw [going _ _ _ _ _ _ _ go]
    refine ⟨?_,by have := step.2; dsimp only; omega⟩
    simp only [Proceeds,next]
    exact ⟨go,aligned,by omega,trivial,step.1⟩
  rw [staying _ _ _ _ _ _ _ go]
  simp only [Proceeds,next]
  exact ⟨⟨before,half,by omega,trivial,trivial⟩,by omega⟩

theorem forward (h : Ready L Q bits r t a) (hu : u ≤ t) (hx : x < L) :
    let z := loop (bits+1) (tick (bits,u,false) a) (0,2^bits,r 0 x)
    z.1.2.2 = r u x ∧ z.2 ≤ 1+(bits+1)*(56+12*bits+2) := by
  have start : Proceeds bits r u x 0 (0,2^bits,r 0 x) := by
    have le := hu.trans h.dates
    have pos : 0 < 2^bits := by positivity
    simp only [Proceeds,Nat.sub_zero,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact ⟨Nat.zero_le _,dvd_zero _,by omega,trivial,trivial⟩
  obtain ⟨ok,price⟩ := loop_bound (Proceeds bits r u x) start
    (fun _ hi _ => h.go hu hx hi)
  refine ⟨?_,price⟩
  simp only [Proceeds,Nat.sub_self,pow_zero] at ok
  obtain ⟨before,_,close,_,value⟩ := ok
  rw [value,show (loop (bits+1) (tick (bits,u,false) a) (0,2^bits,r 0 x)).1.1 = u by omega]

end Ready
end GMP.Tour.History
