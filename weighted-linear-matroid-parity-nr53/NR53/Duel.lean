import NR53.ClassKey
import NR53.CursorTable
import UMP.RootScan

/-! At one center, find two incident live labels with different
low directions. If they share the high direction, either of them can
serve as the first member in a high comparison. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Buffered.Duel
open Finset UMP.Root
variable {F : Type} [Field F] [DecidableEq F]

abbrev Test (F : Type) := ((ℕ × ℕ) × Panel F) × (Mem ℕ × Mem ℕ) × (Mem F × Mem F)

abbrev height (d : Test F) := d.1.1.1
abbrev width (d : Test F) := d.1.1.2
abbrev data (d : Test F) := d.1.2
abbrev top (d : Test F) := d.2.1.1
abbrev key (d : Test F) := d.2.1.2
abbrev f (d : Test F) := d.2.2.1
abbrev g (d : Test F) := d.2.2.2
abbrev ray (d : Test F) (i : ℕ) := column (data d) i

def live (d : Test F) (i : ℕ) := decide (top d i < height d) &&
  (!(decide (f d i = 0)) || !(decide (g d i = 0)))
def diff (d : Test F) (i j : ℕ) := !(decide (f d i * g d j - f d j * g d i = 0))

def seek (n : ℕ) (q : ℕ → Bool) : ℕ :=
  leastTime n n (fun i => if q i then i else n)

def alpha (d : Test F) := seek (width d) (live d)
def gamma (d : Test F) := seek (width d) (fun j => live d j && diff d (alpha d) j)

structure Accurate (d : Test F) : Prop where
  row : ∀ i < width d, top d i = lead (height d) (ray d i)
  known : Faithful (height d) (width d) (data d) (key d)

def InPlay (d : Test F) (i : ℕ) :=
  i < width d ∧ top d i < height d ∧ Incident (f d) (g d) i

def Candidate (d : Test F) (i j a b : ℕ) :=
  i < width d ∧ j < width d ∧ Cross (f d) (g d) i j ∧
    a < height d ∧ b < height d ∧ wedge (ray d i) (ray d j) a b ≠ 0

def Eligible (d : Test F) := ∃ i j a b, Candidate d i j a b

variable {d : Test F} {i j a b n : ℕ} {q : ℕ → Bool}

omit [Field F] [DecidableEq F] in
theorem seek_lower (u : i < n) (v : q i = true) : seek n q < n := by
  by_contra! e
  have w := ((least_iff _ _ _ _).mp e).2 _ u
  simp [v,u.not_ge] at w

omit [Field F] [DecidableEq F] in
theorem seek_ok (u : seek n q < n) : q (seek n q) = true := by
  by_contra bad
  apply Nat.not_succ_le_self (seek n q)
  refine (least_iff _ _ _ _).mpr ⟨u,fun i l => ?_⟩
  split
  next yes =>
    have w := ((least_iff n n (fun j => if q j then j else n) (seek n q)).mp le_rfl).2 i l
    rw [ite_eq_left yes] at w
    exact Nat.lt_of_le_of_ne w (fun eq => bad (eq.symm ▸ yes))
  · exact u

theorem live_iff : live d i = true ↔ top d i < height d ∧ Incident (f d) (g d) i := by
  simp [live,Incident]

theorem diff_iff : diff d i j = true ↔ Cross (f d) (g d) i j := by
  simp [diff,Cross,sub_eq_zero]

structure Open (d : Test F) : Prop where
  first : InPlay d (alpha d)
  next : InPlay d (gamma d)
  pair : Cross (f d) (g d) (alpha d) (gamma d)

theorem opened (v : gamma d < width d) : Open d := by
  obtain ⟨l,t⟩ := Bool.and_eq_true _ _ |>.mp (seek_ok (q := fun j =>
    live d j && diff d (alpha d) j) v)
  have h := seek_lower v l
  exact ⟨⟨h,live_iff.mp (seek_ok h)⟩,⟨v,live_iff.mp l⟩,diff_iff.mp t⟩

theorem Candidate.both (h : Candidate d i j a b) (e : Accurate d) :
    InPlay d i ∧ InPlay d j := by
  obtain ⟨u,v,c,ha,hb,n⟩ := h
  refine ⟨⟨u,?_,c.left⟩,v,?_,c.flip.left⟩
  · rw [e.row i u]
    by_contra l
    exact n (by simp [wedge,lead_miss l ha,lead_miss l hb])
  · rw [e.row j v]
    by_contra l
    exact n (by simp [wedge,lead_miss l ha,lead_miss l hb])

theorem Eligible.opened (h : Eligible d) (e : Accurate d) : gamma d < width d := by
  obtain ⟨i,j,a,b,m⟩ := h
  obtain ⟨u,v⟩ := m.both e
  have z := seek_lower u.1 (live_iff.mpr u.2)
  have inc : Incident (f d) (g d) (alpha d) := (live_iff.mp (seek_ok z)).2
  by_cases t : Cross (f d) (g d) (alpha d) i
  · exact seek_lower (q := fun j => live d j && diff d (alpha d) j) u.1
      (Bool.and_eq_true _ _ |>.mpr ⟨live_iff.mpr u.2,diff_iff.mpr t⟩)
  · have k : Cross (f d) (g d) (alpha d) j :=
      by_contra fun k => tied_rows inc (fun q => t q.flip) k m.2.2.1
    exact seek_lower (q := fun j => live d j && diff d (alpha d) j) v.1
      (Bool.and_eq_true _ _ |>.mpr ⟨live_iff.mpr v.2,diff_iff.mpr k⟩)

end NR53.Buffered.Duel
