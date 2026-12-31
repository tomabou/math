import Rank2.Internal.SeatSort

/-! A live array of slot tags. Zero denotes a vacant slot, otherwise
a tag is one plus the corresponding variable index. Initialization,
membership, vacancy and overwrites are compiled to primitive operations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Layout.Seat
open Internal Large Large.Flow
variable {m q n k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {s : Layout m q} {i : Fin m} {j : Fin q} {S : Area m} {g : Gauge K}
  {W : Wire} {x : W K}

abbrev Tape (q : ℕ) := Table (Fin q) Index

def tag (u : Option (Fin m)) : ℕ := u.elim 0 (fun i => i.val+1)

@[simp] theorem tag_eq (u : Option (Fin m)) (i : Fin m) :
    tag u = i.val+1 ↔ u = some i := by
  cases u <;> simp [tag,← Fin.ext_iff]

@[simp] theorem tag_empty (u : Option (Fin m)) : tag u ≤ 0 ↔ u.isNone = true := by
  cases u <;> simp [tag]

def tape (s : Layout m q) : Tape q K := fun j => tag (s.slot j)

omit [DecidableEq K] in
theorem small (g : Gauge K) (s : Layout m q) : Low g 0 (Tape q) (tape s) :=
  fun _ => trivial

def begin (s : Layout m q) : Code W (Tape q) := .tab fun j => .number (tag (s.slot j))

theorem begin_ok (g : Gauge K) (x : W K) (s : Layout m q) :
    Cost g (begin s) x (tape s) (3*q) 0 := by
  have ht := Cost.table fun j => Cost.number g x (tag (s.slot j))
  rw [Fintype.card_fin,Nat.mul_comm q] at ht
  exact ht

def read (j : Fin q) : Code (Tape q) Index := .atIdx .arg j

theorem read_ok (g : Gauge K) (s : Layout m q) (j : Fin q) :
    Cost g (read j) (tape s) (tag (s.slot j)) 2 0 :=
  (Cost.arg (small g s)).get _

def differs (i : Fin m) (j : Fin q) : Code (Tape q) Flag :=
  let x := (Code.number (i.val+1) : Code (Tape q) Index)
  Frag.opposite (Frag.both (.le (read j) x) (.le x (read j)))

theorem differs_ok (g : Gauge K) (s : Layout m q) (i : Fin m) (j : Fin q) :
    Tests g (differs i j) (tape s) (s.slot j ≠ some i) 12 0 := by
  have hx := Cost.number g (A:=Tape q) (tape s) (i.val+1)
  have hy := read_ok g s j
  exact ((hy.le hx).both (hx.le hy)).opposite.iff (by rw [← le_antisymm_iff,tag_eq])

def fresh (i : Fin m) : Code (Tape q) Flag := Frag.everyList (differs i) (List.finRange q)

theorem fresh_ok (g : Gauge K) (s : Layout m q) (i : Fin m) :
    Tests g (fresh i) (tape s) (i ∉ s.area) (14*q+1) 0 := by
  have hp := differs_ok g s i
  unfold Tests at hp
  choose a ha he using hp
  refine ⟨(List.finRange q).all a,?_,?_⟩
  · simpa [fresh,Nat.mul_comm] using Cost.everyList (List.finRange q) ha
  · simpa only [List.all_eq_true,List.mem_finRange,forall_const,he] using
      (show (∀ j, s.slot j ≠ some i) ↔ i ∉ s.area by simp)

def vacancy : List (Fin q) → Flow (Tape q) (Tape q) (Option (Fin q))
  | [] => ret none
  | j::l => test (.le (read j) (.number 0)) (ret (some j)) (vacancy l)

theorem vacancy_ok (g : Gauge K) (s : Layout m q) (l : List (Fin q)) :
    Holds (vacancy l) (height g) (tape s) (tape s)
      (l.find? fun j => (s.slot j).isNone) (5*l.length) 0 := by
  induction l with
  | nil => exact ret_spec ..
  | cons j l ih =>
    have ht := ((read_ok g s j).le (Cost.number g _ 0)).iff (tag_empty _)
    rw [vacancy,List.find?_cons,List.length_cons]
    cases he : (s.slot j).isNone with
    | true => exact (test_yes (ht.flag true (by simp [he])).run (ret_spec ..)).weaken (by omega) le_rfl
    | false => exact (test_no (ht.flag false (by simp [he])).run ih).weaken (by omega) le_rfl

def commit (i : Fin m) (j : Fin q) : Code (Tape q) (Tape q) :=
  .write .arg (.addr j) (.number (i.val+1))

theorem commit_ok (g : Gauge K) (hi : i ∉ s.area) (j : Fin q) :
    Cost g (commit i j) (tape s) (tape (adopt s i j)) 3 0 := by
  have hu : tape (K:=K) (adopt s i j) =
      Function.update (tape (K:=K) s) j (i.val+1) := by
    rw [adopt_eq hi]
    funext k
    by_cases hk : k = j
    · simp [hk,tape,put,tag]
    rw [Function.update_of_ne hk]
    simp [tape,put,hk]
  rw [hu]
  exact (Cost.arg (small g s)).set (Cost.addr _ _ _) (Cost.number _ _ _)

end Rank2.Local.Layout.Seat
