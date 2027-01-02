import NR15.Flag.JournalDrive

/-! Every prefix uses the same width, local order and masks as
the original book. The cost of a turn is independent of the values
already computed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}
variable {X : Type}

variable {a : Start F X} {f : Program F X}

theorem partial_log (f : Program F X) (a : Start F X) (q : ℕ) :
    ∃ v, (loop f a q).1 = fill a.2.1 v := by
  induction q with
  | zero => exact ⟨responses _,rfl⟩
  | succ q ih =>
    obtain ⟨v,b⟩ := ih
    let t := visit (depth (loop f a q).1) a.1.2 q
    let z := (f (ask f a q)).1
    change ∃ v, patched (loop f a q).1 t z = fill a.2.1 v
    rw [b,patched_fill]
    exact ⟨_,rfl⟩

def nextTurn (f : Program F X) (a : Start F X) (q : ℕ) :=
  command (ask f a q) (f (ask f a q))

def permit (u : Permit a.2.1 n r c mass) (f : Program F X) (q : ℕ) :
    Permit (nextTurn f a q).1.1 n r c mass := by
  change Permit (loop f a (q+1)).1 n r c mass
  rw [(partial_log f a (q+1)).choose_spec]
  exact u.filled _

theorem same_hour (f : Program F X) (a : Start F X) (q : ℕ) :
    hour δ (nextTurn f a q).1.1 n r c mass (nextTurn f a q).1.2.1 (nextTurn f a q).1.2.2 =
      hour δ a.2.1 n r c mass a.1.2 q := by
  change hour δ (loop f a (q+1)).1 n r c mass a.1.2 q = _
  rw [(partial_log f a (q+1)).choose_spec]
  rfl

end NR15.Flag.Journal
