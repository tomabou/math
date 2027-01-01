import ULoop
import HeightQ
import HeightAux

/-! # Grids constructed by the uniform controller

A nonempty grid starts at a literal slot. Each later value uses one
arithmetic gate on the preceding entry, and every entry is saved in
the same growing array. The grid is empty when q is zero. The proofs
use the heights of the actual integers and powers at each gate.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform

namespace Job

def gridNext (first : Slot) (step : Slot → Job Slot) :
    {k : ℕ} → Vector Slot k → Job Slot
  | 0, _ => pure first
  | k+1, xs => step xs[k]

def gridForwardBuild (n : ℕ) (first : Slot) (step : Slot → Job Slot) :
    (k : ℕ) → {i : ℕ} → Vector Slot i → i + k = n → Job (Vector Slot n)
  | 0, _, xs, h => pure (h ▸ xs)
  | k+1, i, xs, h => do
    let _ ← visit
    let a ← gridNext first step xs
    let ys ← save xs a
    gridForwardBuild n first step k ys (by omega)

def gridBuild (capacity : ℕ) (first : Slot) (step : Slot → Job Slot)
    (k : ℕ) : Job (Vector Slot k) :=
  gridForwardBuild k first step k (Vector.emptyWithCapacity capacity) (Nat.zero_add _)

def grid (q : ℕ) (first : Slot) (step : Slot → Job Slot) :
    Job (Fin q → Slot) := do
  let xs ← gridBuild q first step q
  return fun i => xs[i.val]

/-- The sequence starting at zero with successive increments by one. -/
def rationalGrid (q : ℕ) : Job (Fin q → Slot) :=
  grid q 0 fun x => add x 1

/-- The sequence starting at one with successive multiplications by a. -/
def powerGrid (q : ℕ) (a : Slot) : Job (Fin q → Slot) :=
  grid q 1 fun x => mul x a

end Job

namespace Checks

section Build
variable {F : Type} [Field F] [Height F] [DecidableEq F] {s : Tape F}
    {first : Slot} {step : Slot → Job Slot} {g : ℕ → F}

private theorem gridForwardBuild (n : ℕ) (base : s.Val first (g 0) 1)
    (next : ∀ k t, s ≤ t → ∀ a, t.Val a (g k) (k+1) →
      Checks t (step a) 6 (k+2) (fun u b => u.Val b (g (k+1)) (k+2)))
    (k : ℕ) {i : ℕ} (xs : Vector Slot i) (h : i+k = n)
    (pref : ∀ j : ℕ, ∀ hj : j < i, s.Val xs[j] (g j) i) :
    Checks s (Job.gridForwardBuild n first step k xs h) (k*14) n
      (fun t ys => ∀ j : ℕ, ∀ hj : j < n, t.Val ys[j] (g j) n) := by
  induction k generalizing s i with
  | zero =>
    rw [Job.gridForwardBuild]
    simp only [Nat.add_zero] at h
    subst i
    exact .done pref
  | succ k ih =>
    rw [Job.gridForwardBuild]
    refine (visit s n).bind' (d := 6 + (4 + k*14)) (by omega) le_rfl ?_
    intro t st _ _
    have last : Checks t (Job.gridNext first step xs) 6 (i+1)
        (fun v a => v.Val a (g i) (i+1)) := by
      cases i with
      | zero => exact .done (base.use st)
      | succ j => exact next j t st _ ((pref j (Nat.lt_succ_self _)).use st)
    refine last.bind' (d := 4 + k*14) le_rfl (by omega) ?_
    intro u tu a pa
    refine (save u n xs a).bind' (d := k*14) le_rfl le_rfl ?_
    rintro v uv _ rfl
    have sv := (st.trans tu).trans uv
    refine ih (s := v) (base.use sv) (fun j w vw => next j w (sv.trans vw)) _ _ ?_
    intro j hj
    by_cases lt : j < i
    · rw [Vector.getElem_push_lt lt]
      exact ((pref j lt).use sv).mono (Nat.le_succ _)
    · have e : j = i := by omega
      subst j
      rw [Vector.getElem_push_eq]
      exact pa.use uv

private theorem gridBuild (capacity : ℕ) (base : s.Val first (g 0) 1)
    (next : ∀ k t, s ≤ t → ∀ a, t.Val a (g k) (k+1) →
      Checks t (step a) 6 (k+2) (fun u b => u.Val b (g (k+1)) (k+2))) (k : ℕ) :
    Checks s (Job.gridBuild capacity first step k) (k*14) k
      (fun t xs => ∀ i : ℕ, ∀ hi : i < k, t.Val xs[i] (g i) k) := by
  exact gridForwardBuild k base next k (Vector.emptyWithCapacity capacity) (Nat.zero_add _)
    (fun _ h => (Nat.not_lt_zero _ h).elim)

private theorem grid (q : ℕ) (base : s.Val first (g 0) 1)
    (next : ∀ k t, s ≤ t → ∀ a, t.Val a (g k) (k+1) →
      Checks t (step a) 6 (k+2) (fun u b => u.Val b (g (k+1)) (k+2))) :
    Checks s (Job.grid q first step) (q*100+10) q
      (fun t G => t.Vec G (fun i : Fin q => g i.val) q) := by
  unfold Job.grid
  refine (gridBuild q base next q).bind' (d := 0) (by omega) le_rfl ?_
  exact fun _ _ _ ok => .done (fun i => ok i.val i.isLt)

/-- Charge the arithmetic gate using the known height of its actual result. -/
private theorem gridGate (op : Gate) {a b : Slot} {x y z : F} {m n d : ℕ}
    (ha : s.Val a x m) (hb : s.Val b y n) (safe : op ≠ .div)
    (eq : op.eval x y = z) (hz : ht z ≤ d) :
    Checks s (.gate op a b Job.ret) 6 d (fun t c => t.Val c z d) := by
  constructor <;> simp only [Job.run,Outcome.before,ha.eq,hb.eq,eq]
  · exact ⟨⟨ha.valid,hb.valid,fun e => (safe e).elim⟩,trivial⟩
  · exact le_rfl
  · exact max_le hz (Nat.zero_le _)
  · exact s.last z hz

end Build

theorem rationalGrid (s : Tape ℚ) (q : ℕ) :
    Checks s (Job.rationalGrid q) (q*100+10) q
      (fun t G => t.Vec G (fun i : Fin q => (i.val : ℚ)) q) := by
  unfold Job.rationalGrid
  refine grid (g := fun k => (k : ℚ)) q (s.zero.congr (Nat.cast_zero.symm)) ?_
  intro k t _ a h
  exact gridGate .add h t.one (by decide) (Nat.cast_succ k).symm (nat_ht (k+1))

theorem powerGrid {F : Type} [Field F] [DecidableEq (Aux F)]
    {s : Tape (Aux F)} {a : Slot} (h : s.Val a (auxGen F) 1) (q : ℕ) :
    Checks s (Job.powerGrid q a) (q*100+10) q
      (fun t G => t.Vec G (fun i : Fin q => auxGen F ^ i.val) q) := by
  unfold Job.powerGrid
  refine grid (g := fun k => auxGen F ^ k) q (s.one.congr (pow_zero _).symm) ?_
  intro k t st b hb
  exact gridGate .mul hb (h.use st) (by decide) (pow_succ _ k).symm
    ((auxGen_pow_ht F (k+1)).trans (Nat.le_succ _))

end Checks
end SymbolicRank.Uniform
