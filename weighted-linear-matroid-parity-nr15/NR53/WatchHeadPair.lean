import NR53.WatchHeadSeek
import NR53.FixedLogic

/-! A general predicate may cost more than a scalar lookup. Each skipped test is charged exactly once plus the final check. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reserve.Head
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}
  {i j k n : ℕ} {d : Ids} {f : ℕ → Bool}

abbrev Query (X : Type) := (X × Ids) × ℕ

def move (f : X → ℕ → Bool) (z : Query X) : Query X :=
  (z.1,seek (f z.1.1) z.1.2 z.2)

def fee (f : X → ℕ → Bool) (T : X → ℝ) (z : Query X) : ℝ :=
  ((move f z).2 - z.2 + 1 : ℕ) * T z.1.1

theorem fee_one (f : X → ℕ → Bool) {T : X → ℝ} (b : Budget T) (z : Query X) :
    T z.1.1 ≤ fee f T z :=
  le_mul_of_one_le_left (le_trans zero_le_one (b _)) (by simp)

theorem fee_step (f : X → ℕ → Bool) {T : X → ℝ} (z : Query X)
    (a : cont (f z.1.1) z.1.2 z.2) :
    T z.1.1 + fee f T (z.1,z.2+1) ≤ fee f T z := by
  simp only [fee,move,seek_step a]
  have l := (range_seek (f z.1.1) z.1.2 (z.2+1)).1
  rw [show seek (f z.1.1) z.1.2 (z.2+1)-z.2+1 =
    1+(seek (f z.1.1) z.1.2 (z.2+1)-(z.2+1)+1) by omega]
  push_cast
  exact le_of_eq (by ring)

/-! Guarded search. The saved cursor and length, including the runtime fuel, are scalar arguments. -/
theorem paid_move {f : X → ℕ → Bool} {T : X → ℝ} (b : Budget T)
    (p : Paid F id (fun j : X × ℕ => f j.1 j.2) (fun j => T j.1)) :
    Paid F id (move f) (fee f T) := by
  let v := Fixed.var (F:=F) (X:=Query X)
  let g := fun z : Query X => cont (f z.1.1) z.1.2 z.2
  let U := fun z : Query X => T z.1.1
  have h : Budget U := fun z => b _
  have s : Paid F id g U := by
    have q := (v.fst.fst.pair (v.fst.snd.snd.get v.snd)).paid id h
    have m := q.seq (p.pull (fun z : Query X => (z.1.1,z.1.2.2 z.2)))
    exact (((v.snd.lt v.fst.snd.fst).paid id h).pair m).thenFixed
      (Fixed.left.both Fixed.right.neg) h
  let a := fun z : Query X => (z.1,z.2+1)
  have l : Paid F id a U := (v.fst.pair (v.snd.inc (.num 1))).paid id h
  refine Paid.runWhile (g:=g) (n:=fun z : Query X => z.1.2.1)
    (fun z => z.1.2.1-z.2) (fun _ => Nat.sub_le ..) h (fee_one f b) ?_
    (v.fst.snd.fst.paid id (fun z => (h z).trans (fee_one f b z))) s
    (fun j => a j.val) ?_ (l.pull Subtype.val)
  · intro z c
    exact Prod.ext rfl (seek_end c)
  rintro ⟨z,c⟩
  refine ⟨a z,?_,Prod.ext rfl (seek_step c),rfl,fee_step f z c⟩
  have u := (cont_iff.mp c).1
  change z.1.2.1-(z.2+1) < z.1.2.1-z.2
  omega

/-! The left and right cursors are independent. Each unit of their potential is an actual unread list entry. -/
section
variable {T : X → ℝ} {g : X → ℕ → Bool} {z : X} {s : Sides}

abbrev Pointers := ℕ × ℕ
abbrev Both (X : Type) := (X × Sides) × Pointers

def pointer (a : Pointers) (b : Bool) := if b then a.1 else a.2

def shifted (f : ℕ → Bool) (s : Sides) (a : Pointers) : Pointers :=
  (seek f s.1.1 a.1,seek f s.2.1 a.2)

def valid (s : Sides) (a : Pointers) := ∀ b, pointer a b ≤ (sideAt s b).1.1
def credit (s : Sides) (a : Pointers) := (s.1.1.1-a.1) + (s.2.1.1-a.2)
def work (a b : Pointers) := (b.1-a.1+1) + (b.2-a.2+1)

theorem pointer_shift (f : ℕ → Bool) (s : Sides) (a : Pointers) (b : Bool) :
    pointer (shifted f s a) b = seek f (sideAt s b).1 (pointer a b) := by cases b <;> rfl

theorem charge {a : Pointers} (h : valid s a) (f : ℕ → Bool) :
    let y := shifted f s a
    work a y + credit s y = credit s a + 2 := by
  have l : a.1 ≤ s.1.1.1 := h true
  have r : a.2 ≤ s.2.1.1 := h false
  obtain ⟨x,y,_⟩ := range_seek f s.1.1 a.1
  obtain ⟨u,v,_⟩ := range_seek f s.2.1 a.2
  dsimp only [shifted,credit,work]
  omega

def advance (g : X → ℕ → Bool) (x : Both X) := shifted (g x.1.1) x.1.2 x.2
def total (g : X → ℕ → Bool) (T : X → ℝ) (x : Both X) :=
  (work x.2 (advance g x):ℝ) * T x.1.1

end

end NR53.Reserve.Head
