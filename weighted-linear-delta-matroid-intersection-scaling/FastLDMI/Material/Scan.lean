import FastLDMI.Material.Tape

/-!
# The static scan

Copy the initial table into a private workspace, and allocate the
snapshot table. Before an entry of the workspace can be overwritten,
the requested row has already been copied to fresh storage.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {T : Tape K n k}

namespace Tape
variable (T : Tape K n k)

def stage (A : Sq K n) : (t : ℕ) → t ≤ k → Result (Sq K n × Rect K k n)
  | 0, _ =>
    let x := tabulate (Bound.given n) fun i => tabulate (Bound.given n) fun j =>
      ⟨A i j,1+1+1+1+1⟩
    let v := tabulate (Bound.given k) fun _ => tabulate (Bound.given n) fun _ => ⟨(0:K),1⟩
    let z := writes (of x.value) T.start
    ⟨(z.value,of v.value),1+x.cost+1+v.cost+2+z.cost+2⟩
  | t+1, h =>
    let y := stage A t (by omega)
    let i : Fin k := ⟨t,h⟩
    let j := T.hub i
    let u := tabulate (Bound.given n) fun x => ⟨y.value.1 j x,1+1+1+1+1⟩
    let v := replace y.value.2 i u.value
    let z := writes y.value.1 (T.after i)
    ⟨(z.value,v),1+1+1+y.cost+3+1+u.cost+2+2+1+z.cost+2+2⟩

def baseCost (n k : ℕ) := 1+rowCost n n 5+1+rowCost k n 1+2+2+2
def tick (n : ℕ) := 18 + loopCost n 5
def stageCost (t : ℕ) (h : t ≤ k) := baseCost n k + t*tick n + 30*T.ink t h

theorem stage_eq (A : Sq K n) (t : ℕ) (h : t ≤ k) :
    T.stage A t h = ⟨(T.ground A t h,T.prefixRows A t),T.stageCost t h⟩ := by
  induction t with
  | zero =>
    simp only [stage,tabulate_uniform,writes_eq,ground,prefix_zero,stageCost,ink,zero_mul,add_zero]
    congr 1
    unfold baseCost rowCost
    norm_num
    omega
  | succ t ih =>
    rw [stage]
    simp only [ih,writes_eq,tabulate_uniform,stageCost,ink,ground]
    rw [T.prefix_succ A ⟨t,h⟩]
    congr 1
    unfold tick
    ring

theorem final (A : Sq K n) :
    T.stage A k le_rfl = ⟨(T.ground A k le_rfl,T.source A),T.stageCost k le_rfl⟩ := by
  rw [stage_eq,prefix_all]

omit [Field K] in
theorem stage_le (a : 0 < n) (b : k ≤ n) :
    T.stageCost k le_rfl ≤ 100*n*n + 30*T.total := by
  unfold stageCost total baseCost tick rowCost loopCost
  nlinarith

end Tape
end
end FastLDMI.Material
