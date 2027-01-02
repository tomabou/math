import NR15.Scan.Only

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι X Y : Type*}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}

variable {V : Type}

def brush (s : Ids) (old f : Mem V) := run s old (fun i a => store a i (f i))

def blank (x : Front.Data F) (σ : Mem ℕ) (v : V) (a : Mem V) : Mem V :=
  fun i => if keep x σ i then a i else v

theorem bristle (j : ℕ) (old f : Mem V) :
    brush (enumerate r n) old f j = if j < n ∧ r j then f j else old j := by
  induction n with
  | zero => simp [brush,run,enumerate,scan]
  | succ n ih =>
    unfold brush at *
    rw [run_step]
    by_cases h : j = n
    · subst j
      cases w : r n <;> simp [store_same,ih,w]
    split <;> simp [store_other _ _ h,ih,show j < n+1 ↔ j < n by omega]

theorem masked (x : Front.Data F) (v : V) (a f : Mem V)
    (d : ∀ i, keep x σ i = true → r i = true) :
    brush (enumerate r n) (blank x σ v a) (blank x σ v f) =
      blank x σ v (paint a f n) := by
  funext i
  rw [bristle]
  simp only [blank,paint_apply]
  by_cases u : keep x σ i = true
  · simp [u,d _ u]
  simp [u]

theorem one_store (x : Front.Data F) (v : V) (a : Mem V) (q : V)
    (d : keep x σ i = true) :
    store (blank x σ v a) i q = blank x σ v (store a i q) := by
  funext j
  by_cases t : j = i
  · subst j; simp [store_same,blank,d]
  simp [blank,store_other _ _ t]


end NR15.Scan
