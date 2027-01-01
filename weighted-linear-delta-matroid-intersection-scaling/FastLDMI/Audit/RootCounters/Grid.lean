import FastLDMI.Audit.RootCounters.Cells

/-! The two shorter dimensions coincide. The root product therefore
uses a different power computation and seed search from `MM.Bank.run`. -/

namespace FastLDMI.RootCounters
open Steps.Arithmetic Platter.Grid MM.Schur

variable {r N b n w : ℕ} {K : Type} [Field K]

/-- The seed search starts with the value one. Its threshold is the
actual return of the preceding multiplication loop. -/
def locate (r N b : ℕ) : Calc (Fin (r+1)) :=
  next (powerRun b r) fun t => enter (seekRun r t 1 N)

theorem locate_eq (r N b : ℕ) :
    post (locate r N b) = Platter.Grid.choose r N b := by
  apply realize
  unfold locate Platter.Grid.choose
  rw [entered]
  exact joined (counted ..) (fun _ => located ..)

theorem locate_time (r N b : ℕ) :
    (enter (locate r N b)).record.length ≤ 12+15*r := by
  have k := choose_time r N b
  rw [← locate_eq] at k
  change (locate r N b).record.length + 1 ≤ _
  rw [Nat.add_comm]
  exact k

theorem locate_safe (rN : 0 < r) (p : 0 < N) (q : b ≤ N) :
    Within (r + N^r) (enter (locate r N b)).record := by
  have a : r ≤ r + N^r := Nat.le_add_right _ _
  have c : N^r ≤ r + N^r := Nat.le_add_left _ _
  have u : N ≤ r + N^r := (Nat.le_self_pow rN.ne' _).trans c
  have s : b^r ≤ r + N^r := (Nat.pow_le_pow_left q _).trans c
  simp only [locate,within_enter,within_next,power_value]
  exact ⟨power_within p q le_rfl a c,
    seek_within p a s u (by rw [one_mul]; exact c)⟩

/-- Read the selected entry of the same bank and run the original
matrix program. The index is available before the matrix call. -/
def grid (p : MM.Bank) (N : ℕ) (A : Rect K n b) (B : Sq K b) := do
  let _ ← Pulse.ref p.steps
  let i ← post (locate p.steps N b)
  let s ← Pulse.read p.seeds i
  let m ← Pulse.invoke (s.run N A B)
  Pulse.ref (Matrix.of m)

theorem grid_eq (p : MM.Bank) (N : ℕ) (A : Rect K n b) (B : Sq K b) :
    grid p N A B = Platter.Grid.run p N A B := by
  simp only [grid,Platter.Grid.run,locate_eq]

theorem grid_step (p : MM.Bank) (e : Eligible N b w)
    (A : Rect K n b) (B : Sq K b) :
    let t := locate p.steps N b
    let y := (p.seeds t.value).run N A B
    (Platter.Grid.run p N A B).val = Matrix.of y.value ∧
    (Platter.Grid.run p N A B).time = 10 + (enter t).record.length + y.cost ∧
    Within (p.steps + N^p.steps) (enter t).record ∧
    (enter t).record.length ≤ 12+15*p.steps := by
  rw [← grid_eq]
  refine ⟨rfl,?_,locate_safe p.pos e.pos e.fits,locate_time ..⟩
  simp only [grid,Pulse.bind_time,Pulse.invoke_time,Pulse.invoke_val,
    Pulse.ref_time,Pulse.read,post,enter,List.length_cons]
  omega

end FastLDMI.RootCounters
