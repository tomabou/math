import NR53.TrimCost
import NR53.BisectCost
import NR53.TieCheck
import NR53.LabelCode

/-! Decode by the two roster inverses and the singleton inverse.
A singleton that has already disappeared cannot reappear. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
section
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {a : Roster}

abbrev MapBack := Mem ℕ × Mem ℕ × Mem ℕ

def invIds (x : Ids) := Refine.last x.2 x.1

def backIds (a : Roster) : MapBack := (invIds a.1,invIds a.2.1,invIds a.2.2)

abbrev Answer := Mem Bool × Mem Bool

theorem invIds_at {n : ℕ} {B : Selection n} {l : Ids} (g : ↥B ≃ Fin l.1)
    (y : ∀ i, l.2 (g i).val = i.val.val) (i : ↥B) :
    invIds l i.val.val = (g i).val := by
  obtain ⟨h,e⟩ := Refine.last_mem l.2 (g i).isLt
  let j := (⟨Refine.last l.2 l.1 (l.2 (g i).val),h⟩ : Fin l.1)
  have b : g.symm j = i := by
    apply Subtype.ext
    apply Fin.ext
    rw [← y,← y,g.apply_symm_apply]
    exact e
  have u := congrArg (fun i => (g i).val) b
  rw [g.apply_symm_apply] at u
  unfold invIds
  rw [← y i]; exact u

variable {x : State F} {m : Mem Bool} {K : Selection x.1.pairs} {T : Selection x.1.rows}
  {Q : Finset (Name x.1.pairs (singles x))}
  {o : Order (x.1.decode x.2.1) (singles x) (roster x)}

end

/-! Three inverse arrays and two Boolean output arrays. -/
section
open Finset
variable {F : Type} [Field F] [DecidableEq F] {x : State F}
variable {I : Type*} {T : I → ℝ}

theorem paid_inv (a : I → Ids) (h : Budget T) (l : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => invIds (a i)) T := by
  have v := Fixed.var (F := F) (X := Ids × ℕ)
  exact Refine.paid_last Fixed.left (v.fst.snd.get v.snd) a h l

theorem paid_back (x : I → State F) (y : ∀ i, Valid (x i))
    (h : Budget T) (r : ∀ i, ((x i).1.rows:ℝ) ≤ T i)
    (p : ∀ i, ((x i).1.pairs:ℝ) ≤ T i) :
    Paid F x (fun i => backIds (roster (x i))) T := by
  have a := paid_roster x h r p
  have l (i) : (roster (x i)).1.1 ≤ (x i).1.pairs ∧
      (roster (x i)).2.1.1 ≤ (x i).1.rows ∧ (roster (x i)).2.2.1 ≤ (x i).1.pairs := by
    obtain ⟨o⟩ := (y i).order
    have := o.rows; have := o.total; omega
  exact (a.fst.seq (paid_inv _ h (fun i => (Nat.cast_le.mpr (l i).1).trans (p i)))).pair
    ((a.snd.fst.seq (paid_inv _ h (fun i => (Nat.cast_le.mpr (l i).2.1).trans (r i)))).pair
    (a.snd.snd.seq (paid_inv _ h (fun i => (Nat.cast_le.mpr (l i).2.2).trans (p i)))))

end

end NR53.Ordinary
