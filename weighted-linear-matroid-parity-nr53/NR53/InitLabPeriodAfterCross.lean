import NR53.InitLabPeriodScalar
import NR53.InitLabPeriodPath

/-! Stop at the first strict crossing of any remaining length, including a threshold moving with elapsed period time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix
variable {mask : Mem Bool} {ρ len : Mem ℕ}
open scoped Classical

namespace Bound

def checkNext (D : ℕ) (h : Pile F) (q : ℕ × ℕ) :=
  if q.1 < h.2.1 ∧ q.2 + lengthAt h q.1 ≤ D then
    (q.1+1,q.2+lengthAt h q.1) else q

def progress (D : ℕ) (h : Pile F) :=
  scan (0,0) (fun _ => checkNext D h)

def crossing (D : ℕ) (h : Pile F) := (progress D h (D+1)).1

theorem progress_ok (D : ℕ) (h : Pile F) (t : ℕ) :
    let q := progress D h t
    q.1 ≤ h.2.1 ∧ q.2 = pathLength h q.1 ∧ q.2 ≤ D ∧
      (q.1 = t ∨ q.1 = h.2.1 ∨ D < pathLength h (q.1+1)) := by
  induction t with
  | zero => exact ⟨Nat.zero_le _,(path_zero _).symm,Nat.zero_le _,.inl rfl⟩
  | succ t ih =>
    obtain ⟨l,p,b,y⟩ := ih
    rw [show progress D h (t+1) = checkNext D h (progress D h t) from rfl]
    dsimp only [checkNext]
    split
    next z =>
      have q := z.1
      have u := z.2
      rw [p,← path_next] at u
      exact ⟨q,by rw [path_next,p],z.2,Or.inl (congrArg Nat.succ (by omega))⟩
    next z =>
      refine ⟨l,p,b,.inr ?_⟩
      rw [p,← path_next] at z
      omega

theorem reached (v : TrueDepth h) (D : ℕ) :
    crossing D h ≤ h.2.1 ∧ pathLength h (crossing D h) ≤ D ∧
    (crossing D h < h.2.1 → D < pathLength h (crossing D h+1)) := by
  obtain ⟨l,p,b,y⟩ := progress_ok D h (D+1)
  rw [p] at b
  have e := depth_bound v l
  unfold crossing
  exact ⟨l,b,fun q => by omega⟩

theorem fixed_checkNext {f : X → Pile F} {d : X → ℕ} {q : X → ℕ × ℕ}
    (b : Fixed F f) (a : Fixed F d) (e : Fixed F q) :
    Fixed F (fun x => checkNext (d x) (f x) (q x)) := by
  have v := e.snd.inc (fixed_length b e.fst)
  have l := (e.fst.lt b.snd.fst).both (v.leN a)
  exact (l.branch ((e.fst.inc (.num 1)).pair v) e).congr (by intro x;simp [checkNext])

end Bound

end NR53.Branched.Rescan.Period
