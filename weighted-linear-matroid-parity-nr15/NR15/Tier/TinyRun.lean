import NR15.Tier.TinyLane

/-! A run at one of the two pivots fixes that coordinate. Its
action is therefore a single shear by the accumulated coefficient. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Tiny
open NR53 NR53.Phys NR53.Front
variable {F : Type} [Field F] {x y : Lane F} {b r : ℕ}

structure Paired (x y : Lane F) (b : ℕ) : Prop where
  short : b ≤ size x
  valid : Valid x
  apart : key x ≠ key y
  agree : ∀ l, 0 < l → l ≤ b → lead x l = lead y l
  pair : ∀ l, 0 < l → l ≤ b → lead x l = key x ∨ lead x l = key y
  zero : ∀ l, l < b → lead x (l+1) = key x → gain x l = 0

theorem Paired.restrict (h : Paired x y b) (l : r ≤ b) : Paired x y r :=
  ⟨l.trans h.short,h.valid,h.apart,fun _ p a => h.agree _ p (a.trans l),
    fun _ p a => h.pair _ p (a.trans l),fun _ a => h.zero _ (a.trans_le l)⟩

theorem Paired.pay (a : Paired x y b) (v : Paired y x b)
    (p : 0 < b) (k : lead x b = key x) : credit x (skip y b) < credit x b := by
  let r := skip y b
  have u : r < b := (skip_spec y p).1
  have t : lead x (r+1) = key x := by
    rcases (show r+1 ≤ b from u).eq_or_lt with e|e
    · rwa [e]
    exact (a.pair _ (Nat.succ_pos _) e.le).resolve_right
      (fun w => v.valid.clear v.short (Nat.lt_succ_self r) e
        ((a.agree _ (Nat.succ_pos _) e.le).symm.trans w))
  have j : r = 0 ∨ lead x r ≠ key x := by
    rcases v.valid.before v.short p with l|l
    · exact .inl l
    by_cases g : r = 0
    · exact .inl g
    exact .inr (fun e => a.apart ((e.symm.trans (a.agree r (Nat.pos_of_ne_zero g) u.le)).trans l))
  apply lt_of_lt_of_le _ (credit_mono x (show r+1 ≤ b from u) a.short)
  rw [credit_step x (u.trans_le a.short),ite_eq_left ⟨t,j⟩]
  exact Nat.lt_succ_self _

def cut (x y : Lane F) (b : ℕ) := if lead x b = key x then skip y b else skip x b
def count (x y : Lane F) (b : ℕ) := credit x b + credit y b

theorem diminish (a : Paired x y b) (v : Paired y x b) (p : 0 < b) :
    cut x y b < b ∧ count x y (cut x y b) < count x y b := by
  unfold cut count
  split
  next e =>
    have l := (skip_spec y p).1
    exact ⟨l,Nat.add_lt_add_of_lt_of_le (a.pay v p e) (credit_mono y l.le v.short)⟩
  next e =>
    have l := (skip_spec x p).1
    have h := (a.agree _ p le_rfl).symm.trans ((a.pair _ p le_rfl).resolve_left e)
    exact ⟨l,Nat.add_lt_add_of_le_of_lt (credit_mono x l.le a.short) (v.pay a p h)⟩

structure Rec (x : Lane F) (f g : ℕ → F) (b : ℕ) : Prop where
  step : ∀ l, l < b → f (l+1) = f l - g l * gain x l

variable {f g : ℕ → F}

theorem Rec.run (a : Paired x y b) (v : Paired y x b) (p : 0 < b)
    (k : lead x b = key x) (t : Rec x f g b) (s : Rec y g f b) :
    f b = f (skip y b) - g (skip y b) * (total x b - total x (skip y b)) ∧
    g b = g (skip y b) - f (skip y b) * (total y b - total y (skip y b)) := by
  let r := skip y b
  have same (m : ℕ) (l : r < m) (u : m ≤ b) : lead x m = key x := by
    rcases u.eq_or_lt with e|e
    · rwa [e]
    exact (a.pair m (Nat.zero_lt_of_lt l) u).resolve_right
      (fun w => v.valid.clear v.short l e ((a.agree m (Nat.zero_lt_of_lt l) u).symm.trans w))
  have z (m : ℕ) (l : r ≤ m) (u : m ≤ b) :
      total x m = total x r ∧ f m = f r ∧ g m = g r - f r * (total y m - total y r) := by
    induction m, l using Nat.le_induction with
    | base => simp
    | succ m l ih =>
      obtain ⟨e,j,h⟩ := ih (by omega)
      have l₀ := a.zero _ u (same _ (Nat.succ_le_succ l) u)
      rw [a.valid.sum (lt_of_lt_of_le u a.short),v.valid.sum (lt_of_lt_of_le u v.short),
        t.step m u,s.step m u,l₀,e,j,h,add_zero,mul_zero,sub_zero]
      refine ⟨rfl,rfl,?_⟩
      ring
  obtain ⟨e,j,h⟩ := z b (skip_spec y p).1.le le_rfl
  rw [e,show r = skip y b from rfl,sub_self,mul_zero,sub_zero]
  exact ⟨j,h⟩

theorem replay (a : Paired x y b) (v : Paired y x b) (p : 0 < b)
    (t : Rec x f g b) (s : Rec y g f b) :
    f b = f (cut x y b) - g (cut x y b) * (total x b - total x (cut x y b)) ∧
    g b = g (cut x y b) - f (cut x y b) * (total y b - total y (cut x y b)) := by
  unfold cut
  split
  next e => exact t.run a v p e s
  next e =>
    have h := (a.agree _ p le_rfl).symm.trans ((a.pair _ p le_rfl).resolve_left e)
    exact (s.run v a p h t).symm

end NR15.Tier.Tiny
