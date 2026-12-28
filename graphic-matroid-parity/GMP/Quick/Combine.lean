import GMP.Quick.Gather

/-! # A linear number of tiles times two logarithmic factors -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}


def effort (bits t Q : ℕ) :=
  17+3*bits+(bits+1)*(charge bits (t*Q+1)+2)

def Chart (L : ℕ) (r u : ℕ → ℕ) (p : Table) :=
  ∃ f, Translates L f p ∧ ∀ x < L, u x = f (r x)

attribute [local irreducible] tick

theorem gathered (h : Ready L Q bits r t a) (pos : 0 < L) (small : L ≤ 2^bits) :
    let z := gather (L,bits,t) a
    Chart L (r 0) (r t) z.1 ∧ z.1.size ≤ t*Q+1 ∧ z.2 ≤ effort bits t Q := by
  have first : Follows L Q bits r t 0 (0,2^bits,seed L,seed L) := by
    have le := h.dates
    have w : 0 < 2^bits := by positivity
    simp only [Follows,Nat.sub_zero,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact ⟨Nat.zero_le _,dvd_zero _,by omega,trivial,origin_ok pos _,by simp [seed]⟩
  obtain ⟨ok,price⟩ := loop_bound (n := bits+1) (body := tick (L,bits,t) a)
    (Follows L Q bits r t) first
    (fun _ hi _ => progress h small hi)
  let y := loop (bits+1) (tick (L,bits,t) a) (0,2^bits,seed L,seed L)
  simp only [Follows,Nat.sub_self,pow_zero] at ok
  obtain ⟨before,_,close,_,maps,size⟩ := ok
  have endBy : y.1.1 = t := by unfold y; omega
  rw [endBy] at maps size
  obtain ⟨f,g,move,val⟩ := maps
  simp only [gather,Cost.bind,Cost.add,doubled_eq,origin_eq,ret]
  refine ⟨⟨f,move.forward,val⟩,size,?_⟩
  unfold effort
  omega

end GMP.Tour.Quick
