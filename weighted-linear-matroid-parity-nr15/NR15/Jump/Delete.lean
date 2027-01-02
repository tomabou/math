import NR15.Jump.Cursor

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jump

open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n m i j k u v w l : ℕ} {r s K : Mem Bool} {a : Mem ℕ}

def drop (r : Mem Bool) (k : ℕ) := store r k false
def cut (a : Mem ℕ) (i : ℕ) := store a i (a (a i+1))

theorem smaller (h : drop r k i = true) : r i = true := by
  unfold drop store at h; split at h <;> simp_all

theorem head_of (h : head (drop r k) j) : head r j := h.imp_right smaller

theorem Chain.after (b : Chain K r n a) (g : Valid K r n i) (l : a i < n) :
    First r n (a i + 1) (a (a i + 1)) :=
  b.step _ l (Or.inr (by
    rw [Nat.add_sub_cancel]
    exact (b.cursor g).2.2.1.resolve_left l.ne))

theorem Chain.priority (b : Chain K r n a) (g : Valid K r n i)
    (l : a i < n) (d : K (a i) = false) : head r i := by
  rcases g.2 with e | e
  · exact e
  rw [b.gate i g.1 e] at l d
  simp [e.resolve_left l.ne] at d

theorem Chain.modified (b : Chain K r n a) (g : Valid K r n i)
    (l : a i < n) (d : K (a i) = false) :
    head (drop r (a i)) i ∧ ¬stop K n i := by
  have f := b.cursor g
  refine ⟨?_,fun e => ?_⟩
  · rcases b.priority g l d with a₀|a₀
    · exact Or.inl a₀
    by_cases z : i = 0
    · exact Or.inl z
    have u := f.1
    exact Or.inr ((store_other _ _ (by omega : i-1 ≠ a i)).trans a₀)
  rw [b.gate i g.1 e] at l d
  simp [e.resolve_left l.ne] at d

theorem Chain.follow (b : Chain K r n a) (g : Valid K r n i)
    (l : a i < n) :
    First (drop r (a i)) n i (a (a i+1)) := by
  have y := b.cursor g
  obtain ⟨p,q,s,w⟩ := b.after g l
  refine ⟨y.1.trans ((Nat.le_succ _).trans p),q,s.imp_right (fun e => ?_),?_⟩
  · exact (store_other _ _ (Nat.ne_of_gt p)).trans e
  intro t a₀ b₀
  rcases lt_trichotomy t (a i) with v|v|v
  · exact (store_other _ _ v.ne).trans (y.2.2.2 t a₀ v)
  · subst t; exact store_same ..
  exact (store_other _ _ v.ne').trans (w t v b₀)


end NR15.Jump
