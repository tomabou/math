import NR53.ReelBasic
import NR53.TapeCost

/-! A single scan saves the largest stage of each owner. Then every incident position emits exactly one identifier from its owner's final list. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Terminal
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {n i j : ℕ}
    {ι : Type*} {U : ι → ℝ}

section

abbrev Entry := ℕ × ℕ × Ids
abbrev Map := Mem Entry
abbrev Raw := Map × Ids
abbrev Tops := Mem (ℕ × Ids)
def atRow (a : Raw) (i : ℕ) := a.1 (Reel.read a.2 i)
def zeros : Tops := fun _ => (0,0,fun _ => 0)
def post (x : Entry) (b : Tops) :=
  if (b x.1).1 < x.2.1 then store b x.1 x.2 else b
def upto (a : Raw) := scan zeros (fun i => post (atRow a i))
def take (a : Raw) := upto a a.2.1
def place (b : Tops) (x : Entry) := (b x.1).2.2 (x.2.1-1)
def ids (a : Raw) : Ids := (a.2.1,tab 0 a.2.1 (fun i => place (take a) (atRow a i)))
def output (a : Raw) : Mem Bool × Ids := (Tape.mark id (ids a),ids a)

variable (a : Raw) (x : ℕ)
theorem above (b : Tops) (u : Entry) : (b x).1 ≤ (post u b x).1 := by
  unfold post
  split
  · rename_i l
    by_cases h : x = u.1
    · rw [h,store_same];exact l.le
    · rw [store_other _ _ h]
  · rfl

theorem covers {i m : ℕ} (h : i < m) :
    (atRow a i).2.1 ≤ (upto a m (atRow a i).1).1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    have e : upto a (m+1) = post (atRow a m) (upto a m) := rfl
    rw [e]
    by_cases p : i = m
    · subst i
      unfold post
      split
      · rw [store_same]
      · exact le_of_not_gt ‹_›
    · exact (ih (by omega)).trans (above _ _ _)

theorem attained (m : ℕ) (h : 0 < (upto a m x).1) :
    ∃ i < m, (atRow a i).1 = x ∧ (atRow a i).2 = upto a m x := by
  induction m with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ m ih =>
    have e : upto a (m+1) = post (atRow a m) (upto a m) := rfl
    by_cases l : (upto a m (atRow a m).1).1 < (atRow a m).2.1 ∧ (atRow a m).1 = x
    · exact ⟨m,by omega,l.2, by rw [e,post,ite_eq_left l.1,← l.2,store_same]⟩
    · have s : upto a (m+1) x = upto a m x := by
        rw [e,post]
        split
        · rename_i p
          exact store_other _ _ (Ne.symm (fun g => l ⟨p,g⟩))
        · rfl
      rw [s] at h ⊢
      obtain ⟨i,b,q⟩ := ih h
      exact ⟨i,by omega,q⟩

theorem emitted (h : i < a.2.1) :
    (ids a).2 i = place (take a) (atRow a i) := tab_in 0 (fun j => place (take a) (atRow a j)) h

end

/-! Both passes and the scatter of the support mask take linear time in the number of path positions. -/
section
variable {z : X → Raw} {t : X → ℕ} {x : X → Entry} {g : X → Tops}

theorem fixed_at (h : Fixed F z) (q : Fixed F t) : Fixed F (fun i => atRow (z i) (t i)) :=
  h.fst.get (Reel.fixed_read h.snd q)

theorem fixed_post (h : Fixed F x) (b : Fixed F g) :
    Fixed F (fun i => post (x i) (g i)) :=
  Fixed.by_test ((b.get h.fst).fst.lt h.snd.fst) (b.put h.fst h.snd) b

theorem fixed_place (b : Fixed F g) (h : Fixed F x) :
    Fixed F (fun i => place (g i) (x i)) :=
  (b.get h.fst).snd.snd.get (h.snd.fst.dec (.num 1))

theorem paid (a : ι → Raw) (h : Budget U) (l : ∀ i, ((a i).2.1:ℝ) ≤ U i) :
    Paid F a (fun i => output (a i)) U := by
  let f := Fixed.var (F := F) (X := Raw)
  let q := Fixed.var (F := F) (X := (Raw × ℕ) × Tops)
  have v : Paid F a (fun i => take (a i)) U :=
    Fixed.payScan f.snd.fst
      (((Fixed.num 0).pair ((Fixed.num 0).pair (Fixed.num 0).empty)).empty)
      (fixed_post (fixed_at q.fst.fst q.fst.snd) q.snd) a h l
  let b := fun i => (a i,take (a i))
  let c := Fixed.var (F := F) (X := Raw × Tops)
  let w := Fixed.var (F := F) (X := (Raw × Tops) × ℕ)
  have r : Paid F a (fun i => ids (a i)) U :=
    Paid.input.snd.fst.pair ((Paid.input.pair v).seq
      (Fixed.payTab c.fst.snd.fst (.num 0) (fixed_place w.fst.snd
        (fixed_at w.fst.fst w.snd)) b h l))
  exact (r.seq (Tape.paid_mark id Fixed.var _ h l)).pair r

end

end NR53.Terminal
