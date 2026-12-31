import Rank2.Online.Address
import Rank2.Union.Find
import Rank2.Union.Code
import Rank2.Large.Side

/-! Construct an explicit representative array and live set during
the traversal. A live coordinate is inserted precisely when the
earlier search has returned a representative. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys.Locate
open Matrix Run Code Polynomial Internal Local Large Large.Flow
variable {m n w h : ℕ} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {p : Fin n → K} {f : Fin n → Fin n}
  {R : Route m} {i j : Line m} {L : List (Line m)}
  {s : Line m → Option (Line m)}


def atList (s : Line m → Option (Line m)) (L : List (Line m)) : Route m where
  root i := if i ∈ L then (s i).getD i else i
  live := Finset.univ.filter fun i => i ∈ L ∧ (s i).isSome

def empty (m : ℕ) : Route m := ⟨id,∅⟩

def attach (R : Route m) (i j : Line m) : Route m :=
  ⟨Function.update R.root i j,insert i R.live⟩

theorem agree {X Y : Route m} (hr : ∀ i, X.root i = Y.root i)
    (hl : ∀ i, i ∈ X.live ↔ i ∈ Y.live) : X = Y := by
  have he := funext hr
  have ht := Finset.ext hl
  cases X;cases Y;congr

theorem nil : atList s [] = empty m := by
  apply agree <;> intro i <;> simp [atList,empty]

theorem all : atList s (Online.ordered Finset.univ) = plan s := by
  apply agree <;> intro i <;> simp [atList,plan]

theorem inactive (hi : s i = none) : atList s (i::L) = atList s L := by
  apply agree <;> intro r <;> by_cases he : r = i <;> simp [atList,he,hi]

theorem live (hi : s i = some j) : atList s (i::L) = attach (atList s L) i j := by
  apply agree <;> intro r <;> by_cases he : r = i <;> simp [atList,attach,he,hi]

abbrev TableOf (m n : ℕ) := Table (Line m) (Addr (Fin n))
abbrev Tape (m n : ℕ) := Both (Node n) (TableOf m n)

def contents (e : Line m ≃ Fin n) (R : Route m) : TableOf m n K := fun i => e (R.root i)

omit [Field K] [DecidableEq K] in
theorem update (e : Line m ≃ Fin n) (R : Route m) (i j : Line m) :
    contents (K:=K) e (attach R i j) = Function.update (contents e R) i (e j) := by
  funext a; by_cases h : a = i <;> simp [contents,attach,h]

def begin (e : Line m ≃ Fin n) : Code (Node n) (Tape m n) :=
  .pair .arg (.tab fun i => .addr (e i))

theorem begin_ok (e : Line m ≃ Fin n) (g : Gauge K) (x : Node n K) :
    Meets ((begin e).run (height g) x) (x,contents e (empty m)) (3*(2*m)) 0 := by
  have hl : Meets ((.arg : Code (Node n) (Node n)).run (height g) x) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ht := Cost.table fun i => Cost.addr g x (e i)
  exact (pair_meets hl ht.run).weaken (by simp [Line];omega) le_rfl

def write (e : Line m ≃ Fin n) (i j : Line m) : Code (Tape m n) (Tape m n) :=
  .pair .fst (.write .snd (.addr i) (.addr (e j)))

theorem write_ok (e : Line m ≃ Fin n) (g : Gauge K) (x : Node n K)
    (R : Route m) (i j : Line m) :
    Meets ((write e i j).run (height g) (x,contents e R)) (x,contents e (attach R i j)) 3 0 := by
  rw [update]
  exact ⟨rfl,le_rfl,le_rfl⟩

end Rank2.Keys.Locate
