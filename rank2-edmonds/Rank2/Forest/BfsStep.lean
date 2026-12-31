import Rank2.Forest.BfsMove

/-! One complete graph transition. A step consumes a slot, retires a
vertex, tests a new starting vertex, or stays in the finished state. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

namespace Device
open Code Run

abbrev Context (m d : ℕ) := Both (Both (Input m d) (N d)) (Both (H m d) (Board m))

def feed (e : Cables m d) (n : Next d) (z : Config m d) := ((e,n),z.1,board z.2)

def now (m d : ℕ) : Code (Context m d) (Board m) := .seq .snd .snd

def hd (m d : ℕ) : Code (Context m d) (H m d) := .seq .snd .fst

def gate (m d : ℕ) : Code (Context m d) Flag :=
  .le ((now m d).seq (back m)) ((now m d).seq (front m))

def cursor (m d : ℕ) [NeZero m] : Code (Context m d) (Plug d) :=
  .read (hd m d) ((now m d).seq (top m))

def updateHead (m d : ℕ) [NeZero m] : Code (Context m d) (H m d) :=
  .write (hd m d) ((now m d).seq (top m))
    (.read (.seq .fst .snd) ((cursor m d).seq .snd))

def neighbor (m d : ℕ) [NeZero m] : Code (Context m d) (Site m) :=
  let input : Code (Context m d) (Input m d) := .seq .fst .fst
  let item := input.read ((cursor m d).seq .snd)
  (item.seq .snd).seq .snd

def go (m d : ℕ) [NeZero m] : Code (Context m d) (Both (H m d) (Board m)) :=
  .cond (gate m d)
    (.pair (hd m d) ((now m d).seq (startRoot m)))
    (.cond ((cursor m d).seq .fst)
      (.pair (updateHead m d)
        (.seq (.pair (now m d) (neighbor m d)) (cross m)))
      (.pair (hd m d) ((now m d).seq (pop m))))

def tick (m d : ℕ) [NeZero m] : Code (Context m d) (Context m d) :=
  .pair .fst (go m d)

def ticks (m d : ℕ) [NeZero m] : ℕ → Code (Context m d) (Context m d)
  | 0 => .arg
  | j + 1 => .seq (ticks m d j) (tick m d)

variable [NeZero m] {K : Type} [Field K] [DecidableEq K]
    (g : K → ℕ) (e : Cables m d) (n : Next d) (z : Config m d)

theorem tick_ok :
    Meets ((tick m d).run g (feed e n z)) (feed e n (step e n z)) 53 0 := by
  have hi : Meets ((Code.fst (A := Both (Input m d) (N d))
      (B := Both (H m d) (Board m))).run g (feed e n z)) (e,n) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hg : Meets ((gate m d).run g (feed e n z)) (decide (z.2.back ≤ z.2.front)) 1 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hc : Meets (((cursor m d).seq .fst).run g (feed e n z)) (z.1 z.2.top).1 4 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hh : Meets ((hd m d).run g (feed e n z)) z.1 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hb : Meets ((now m d).run g (feed e n z)) (board z.2) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hu : Meets ((updateHead m d).run g (feed e n z))
      (Function.update z.1 z.2.top (n (z.1 z.2.top).2)) 9 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hv : Meets ((neighbor m d).run g (feed e n z)) (e (z.1 z.2.top).2).2.2 5 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  unfold tick go
  refine pair_meets (w := 0) (w' := 53) (b := 0) (b' := 0) hi ?_
  refine cond_meets (w' := 51) (b' := 0) hg ?_
  by_cases hr : z.2.back ≤ z.2.front
  · simp only [step,hr,decide_true,↓reduceIte]
    exact (pair_meets hh (seq_meets hb (startRoot_ok g _))).weaken (by decide) le_rfl
  simp only [step,hr,decide_false, Bool.false_eq_true,↓reduceIte]
  refine cond_meets (w' := 46) (b' := 0) hc ?_
  cases hp : (z.1 z.2.top).1
  · exact (pair_meets hh (seq_meets hb (pop_ok g _))).weaken (by decide) le_rfl
  · exact pair_meets hu (seq_meets (pair_meets hb hv) (cross_ok g _ _))

theorem ticks_ok (j : ℕ) :
    Meets ((ticks m d j).run g (feed e n z)) (feed e n (((step e n)^[j]) z)) (j*53) 0 := by
  induction j with
  | zero => exact ⟨rfl,le_rfl,le_rfl⟩
  | succ j ih =>
    rw [ticks,Nat.succ_mul,Function.iterate_succ_apply']
    exact seq_meets ih (tick_ok g e n _)

end Device

end Rank2.Forest.Bfs
