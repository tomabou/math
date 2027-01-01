import FastLDMI.Global.Depot.Bank

/-! # Enumerating the levels by scalar doubling -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Depot
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}


def climb (n : ℕ) : ℕ → ℕ → ℕ → Pulse ℕ
  | 0, h, _ => do
    let _ ← ref false
    ref h
  | t+1,h,u => do
    let _ ← ref true
    let i ← Pulse.le u n
    test i
      (fun _ => do
        let _ ← minus (t+1) 1
        let h' ← plus h 1
        let y ← plus u u
        climb n t h' y)
      (fun _ => ref h)

theorem climb_le (n b h u : ℕ) : (climb n b h u).time ≤ 10+b*24 := by
  induction b generalizing h u with
  | zero => simp only [climb,bind_time,ref_time]; omega
  | succ b ih =>
    simp only [climb,bind_time,ref_time, Pulse.le,test_time,plus,minus,bind_val,Nat.succ_mul]
    have := ih (h+1) (u+u)
    split <;> omega

theorem climb_ok {n b h u : ℕ} (p : u = 2^(h+1)) (a : h ≤ n.log2) (g : n ≤ b+h) :
    (climb n b h u).val = n.log2 := by
  induction b generalizing h u with
  | zero =>
    change h = _
    have := Nat.log2_le_self n;omega
  | succ b ih =>
    simp only [climb,bind_val,Pulse.le,test_val,decide_eq_true_eq,plus,ref_val]
    split
    · rename_i w
      have : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (p ▸ (by positivity : 0 < 2^(h+1))) w)
      exact ih (by rw [pow_succ _ (h+1),← p,mul_two]) ((Nat.le_log2 this).mpr (p ▸ w))
        (by omega)
    rename_i w
    by_cases t : n = 0
    · simp [t] at a ⊢;omega
    have := (Nat.log2_lt t).mpr (show n < 2^(h+1) from p ▸ lt_of_not_ge w)
    omega

def log (n : ℕ) := do
  let h ← climb n n 0 2
  plus h 1

theorem log_val (n : ℕ) : (log n).val = n.log2+1 :=
  congrArg (· + 1) (climb_ok (u:=2) (h:=0) (b:=n) rfl (Nat.zero_le _) le_rfl)

theorem log_le (n : ℕ) : (log n).time ≤ 14+n*24 := by
  simp only [log,bind_time,plus]; have := climb_le n n 0 2;omega

end
end FastLDMI.Global.Depot
