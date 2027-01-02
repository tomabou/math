import NR15.Flag.RidgeCode
/-! Finite paths read at a local chronological position. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

def slotStep (w : Book F) (L S : Mem ℕ) (q r : ℕ) (s : Mem ℕ) :=
  if below w L q r then store s (S r-1) r else s
def path (w : Book F) (L S : Mem ℕ) (q : ℕ) :=
  NR53.scan (fun _ => 0) (slotStep w L S q)
def list (w : Book F) (L S : Mem ℕ) :=
  tab (fun _ => 0) w.2.1 (fun q => path w L S q w.2.1)

abbrev Data (F : Type) := (Book F × Mem ℕ) × Mem ℕ × Mem Bool × Grid ℕ
def assemble (w : Book F) (L : Mem ℕ) : Data F :=
  ((w,L),size w L,heads w L,list w L (size w L))
def index (x : Cabinet F) := assemble (book x) (levelsAt (book x))

theorem path_at (v : under p q r) (u : r.val < m) (w : m ≤ (Level.directory x).1) :
    path (book x) (levelsAt (book x)) (size (book x) (levelsAt (book x))) q.val m
      (pos p r) = r.val := by
  induction m with
  | zero => omega
  | succ m ih =>
    let s : Slot x := ⟨m,w⟩
    rw [path,NR53.scan,slotStep]
    split
    next h =>
      have t := (below_eq p q s).mp h
      have y : size (book x) (levelsAt (book x)) m - 1 = pos p s := by
        rw [show m = s.val from rfl,size_eq p,Nat.add_sub_cancel]
      rw [y]
      by_cases h : pos p r = pos p s
      · rw [h,store_same]
        exact congrArg Fin.val (v.equal_time t h).symm
      rw [store_other _ _ h]
      exact ih (lt_of_le_of_ne (Nat.le_of_lt_succ u) (fun e =>
        h (congrArg _ (show r = s from Fin.ext e)))) (by omega)
    next h =>
      exact ih (lt_of_le_of_ne (Nat.le_of_lt_succ u) (fun e =>
        h ((below_eq p q s).mpr ((show r = s from Fin.ext e) ▸ v)))) (by omega)

theorem index_len (p : Level.Sound n x) (q : Slot x) :
    (index x).2.1 q.val = pos p q+1 := size_eq p q
theorem index_root (p : Level.Sound n x) (q : Slot x) :
    (index x).2.2.1 q.val = true ↔ root p q := heads_eq p q
theorem index_level (p : Level.Sound n x) (q : Slot x) :
    (index x).1.2 q.val = rank p q := levelsAt_eq p q

theorem lookup (v : under p q r) :
    (index x).2.2.2 q.val (pos p r) = r.val := by
  unfold index assemble list
  simp only [tab_in _ _ (show q.val < (book x).2.1 from q.isLt)]
  exact path_at v r.isLt le_rfl

theorem read (u : k ≤ pos p q) :
    (index x).2.2.2 q.val k = (cell p q k).val := by
  have v := lookup (current u).1
  rwa [(current u).2] at v

end NR15.Flag.Aux.Ridge

