import FastLDMI.Blocking.Sweep
import FastLDMI.Blocking.Init
import FastLDMI.ScalingCode

/-! The whole deterministic blocking sweep on a tower of rectangles
and an alternating centre. Zero layers gives a single alternating table.
An arbitrary target permits stopping after exactly that many successes. -/

namespace FastLDMI.Blocking.Root
open MM

variable {K : Type} [Field K] {n M : ℕ} {s : Shape n} {g : Seed} {r : ℕ}
  {w : Board K s} {L : List (Move s)}

def ValidList (K : Type) [Field K] (s : Shape n) (w : Board K s) (r : ℕ) (L : List (Move s)) :=
  ∃ v, Plays K s w L v ∧ L.length ≤ r ∧ (L.length < r → s.Finished K v)

theorem ValidList.complete (h : ValidList K s w (s.size+1) L) :
    ∃ v, Plays K s w L v ∧ s.Finished K v := by
  obtain ⟨v,t,_,ok⟩ := h
  exact ⟨v,t,ok (Nat.lt_succ_of_le t.length_le)⟩

theorem ValidList.progress (h : ValidList K s w r L) (hr : 0 < r) (a : ¬ s.Finished K w) :
    0 < L.length := by
  obtain ⟨v,t,_,ok⟩ := h
  cases t with
  | nil => exact (a (ok hr)).elim
  | cons => simp

variable [DecidableEq K]

def solve (g : Seed) (s : Shape n) (r : ℕ) (w : Board K s) : Result (List (Move s)) :=
  let u := Machine.init s w
  let z := Machine.sweep g (List.finRange n) u.value r
  ⟨z.value.2,2+u.cost+1+1+1+z.cost+1+1⟩

def task (g : Seed) (s : Shape n) (r : ℕ) :
    Scaling.Task (Board K s) (List (Move s)) :=
  fun w L t => solve g s r w = ⟨L,t⟩

theorem deterministic (g : Seed) (s : Shape n) (r : ℕ) :
    Scaling.Task.Deterministic (task (K := K) g s r) :=
  fun h k => Result.mk.inj (h.symm.trans k)

private theorem estimate (s : Shape n) (b : ℕ) :
    7 + 600*s.size^2 + 21*(1000*(2*b+3))*s.size^2 +
       1000*(2*b+3)*((2*n+2)*n+1) ≤ 80000*(b+1)*s.size^2 := by
  have lo := s.width
  have a : 1 ≤ s.size^2 := by simpa using Nat.pow_le_pow_left s.positive 2
  have b1 : (2*n+2)*n+1 ≤ 3*s.size^2 := by nlinarith
  have b2 := Nat.mul_le_mul_left (1000*(2*b+3)) b1
  nlinarith [Nat.zero_le (b*s.size^2)]

theorem solve_ok (h : Thin g) (fee : Machine.Enough g K s M) (a : Skew w.2) (r : ℕ) :
    ValidList K s w r (solve g s r w).value ∧
      ∃ b : ℕ, b^2 ≤ 2*(solve g s r w).value.length ∧
        (solve g s r w).cost ≤ 80000*(b+1)*s.size^2 + M*b := by
  have z := Machine.sweep_ok h fee (List.finRange n) r (Machine.init_safe a)
  have hist := z.hist
  rw [Machine.init_board] at hist
  refine ⟨⟨_,hist,z.limit,?_⟩,?_⟩
  · intro small
    exact Shape.finished_iff.mpr fun x => z.done small x (List.mem_finRange x)
  · let u := (Machine.init s w).value
    let y := Machine.sweep g (List.finRange n) u r
    let b := y.value.1.groups
    let P := 1000*(2*b+3)
    have ct : y.value.1.twice = 0 + 2*y.value.2.length := z.count
    have bound : b^2 ≤ 2*y.value.2.length := by
      change b*(b+1)+2*y.value.1.pending = _ at ct
      nlinarith
    have time := z.cost P (le_refl _)
    rw [List.length_finRange] at time
    have t : y.cost + y.value.1.potential P + M*0 ≤
        u.potential P + M*b + P*((2*n+2)*n+1) := time
    have pre : u.potential P ≤ 21*P*s.size^2 := Machine.potential_le u (Machine.init_safe a) P
    have ctl := Machine.init_le w
    have main : 7 + 600*s.size^2 + 21*P*s.size^2 + P*((2*n+2)*n+1) ≤
        80000*(b+1)*s.size^2 := estimate s b
    refine ⟨b,bound,?_⟩
    change 2+(Machine.init s w).cost+1+1+1+y.cost+1+1 ≤ _
    omega

end FastLDMI.Blocking.Root
