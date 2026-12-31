import Rank2.Forest.BfsStep

/-! Total cost of the sparse breadth-first search. Both the list
construction and every transition have been compiled to Code. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

namespace Device
open Code Run

def initial (m d : ℕ) [NeZero d] : Code (Input m d) (Context m d) :=
  .keep (arrange (List.finRange d))
    (.pair (.pair .fst (.seq .snd .snd)) (.pair (.seq .snd .fst) (.seq .fst (initialBoard m))))

def program (m d : ℕ) [NeZero m] [NeZero d] : Code (Input m d) (Labels m) :=
  .seq (initial m d) (.seq (ticks m d (steps m d)) (.seq (now m d) .fst))

def search : (m : ℕ) → Code (Input m (m+m)) (Labels m)
  | 0 => .tab fun i => Fin.elim0 i
  | _+1 => program _ _

def output : {m : ℕ} → Cables m (m+m) → Fin m → Ticket m
  | 0, _ => Fin.elim0
  | _+1, e => (sweep e).label

theorem result_search {e : Cables m (m+m)} (hs : ∀ u v, edge e u v → edge e v u) :
    Result (edge e) (output e) := by
  cases m with
  | zero => constructor <;> intro v <;> exact Fin.elim0 v
  | succ => exact result _ hs

variable {K : Type} [Field K] [DecidableEq K] (g : K → ℕ) (e : Cables m d)

theorem initial_ok [NeZero d] : Meets ((initial m d).run g e)
    (feed e (lists e).2 ((lists e).1, Scan.start m)) (4*m+17*d+(9*m+3)) 0 := by
  let z := (e,lists e)
  have he : Meets ((Code.fst (A := Input m d) (B := Links m d)).run g z) e 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hh : Meets (((Code.snd (A := Input m d) (B := Links m d)).seq .fst).run g z)
      (lists e).1 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hn : Meets (((Code.snd (A := Input m d) (B := Links m d)).seq .snd).run g z)
      (lists e).2 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h := keep_meets (links_ok g e)
    (pair_meets (pair_meets he hn) (pair_meets hh (seq_meets he (initialBoard_ok g e))))
  exact h.weaken (by simp) le_rfl

theorem program_ok [NeZero m] [NeZero d] : Meets ((program m d).run g e)
    (fun i => card ((sweep e).label i)) (119*m + 70*d + 3) 0 := by
  let z := ((lists e).1,Scan.start m)
  let z' := ((step e (lists e).2)^[steps m d]) z
  have hout : Meets (((now m d).seq .fst).run g (feed e (lists e).2 z'))
      (fun i => card (z'.2.label i)) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (seq_meets (initial_ok g e)
    (seq_meets (ticks_ok g e _ z _) hout)).weaken (by unfold steps; omega) le_rfl

theorem search_ok (e : Cables m (m+m)) :
    Meets ((search m).run g e) (fun i => card (output e i)) (259*m+3) 0 := by
  cases m with
  | zero =>
    rw [search]
    refine (Code.tab_meets (w := 0) (b := 0) ?_).weaken (by simp) le_rfl
    intro i
    exact Fin.elim0 i
  | succ m => exact (program_ok g e).weaken (by omega) le_rfl

end Device

end Rank2.Forest.Bfs
