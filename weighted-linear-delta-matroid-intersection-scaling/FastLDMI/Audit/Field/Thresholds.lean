import FastLDMI.Audit.Field.Sizes

/-! The finite bank compares two powers of size parameters. All
intermediate products are bounded by one fixed polynomial in the
size. The path relation below records only successor transitions that
can actually be executed. -/
namespace FastLDMI.Audit.FieldCheck
open MM

inductive Reached (N L r : ℕ) : ℕ → ℕ → Prop
  | start : Reached N L r r (Bank.repeated N r).value
  | next {j b : ℕ} : Reached N L r (j+1) b → ¬ L ≤ b → Reached N L r j (b*N)

variable {N k r L j b : ℕ}

theorem threshold (e : Reached N L r j b) :
    ∃ i, i+j = 2*r ∧ b = (Bank.repeated N i).value := by
  induction e with
  | start => exact ⟨r,by omega,rfl⟩
  | next _ _ ih =>
    obtain ⟨i,h,rfl⟩ := ih
    exact ⟨i+1,by omega,by rw [Bank.repeated_eq,Bank.repeated_eq,Nat.pow_succ]⟩

theorem table_sizes (b : Bank) (h : k ≤ N) :
    let r := b.steps
    let limit := (N+1)^(2*r)
    (∀ i ≤ 2*r, (Bank.repeated k i).value ≤ limit) ∧
    (∀ i ≤ r, (Bank.repeated N i).value ≤ limit) ∧
    (∀ j a, Reached N (Bank.repeated k (2*r)).value r j a → a ≤ limit) := by
  let r := b.steps
  have le (x : ℕ) (u : x ≤ N) (i : ℕ) (v : i ≤ 2*r) :
      (Bank.repeated x i).value ≤ (N+1)^(2*r) := by
    rw [Bank.repeated_eq]
    exact (Nat.pow_le_pow_left (u.trans (Nat.le_succ N)) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) v)
  exact ⟨le k h,fun i hi => le N le_rfl i (hi.trans (by omega : r ≤ 2*r)),
    fun j a t => by
      obtain ⟨i,v,e⟩ := threshold t
      rw [e]
      exact le N le_rfl i ((Nat.le_add_right i j).trans v.le)⟩

end FastLDMI.Audit.FieldCheck
