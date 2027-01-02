import NR53.Amortized
import NR53.Argmax

/-! The occupied prefix of a flat array of records. Emission writes one
record handle. Extending a chunk cannot change an earlier record. -/
set_option autoImplicit false
namespace NR53.Concat
open Finset

section

abbrev Chunk (Y : Type) := ℕ × Mem Y
variable {F X Y : Type} [Field F] [DecidableEq F]
  {i j k m n : ℕ} {p : Chunk Y} {v : ℕ → Y}
  {l : ℕ → ℕ} {f : ℕ → ℕ → Y} {y : Y}

def push (p : Chunk Y) (z : Y) : Chunk Y := (p.1+1,store p.2 p.1 z)
def append (p : Chunk Y) (v : ℕ → Y) := scan p (fun j g => push g (v j))
def cat (y : Y) (l : ℕ → ℕ) (f : ℕ → ℕ → Y) :=
  scan (0,fun _ => y) (fun i g => append g (f i) (l i))
def width (l : ℕ → ℕ) (n : ℕ) := ∑ k ∈ range n, l k
def idAt (l : ℕ → ℕ) (k i : ℕ) := width l k+i

theorem count (p : Chunk Y) (v : ℕ → Y) (n : ℕ) : (append p v n).1 = p.1+n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem old (p : Chunk Y) (v : ℕ → Y) {i : ℕ} (l : i < p.1) (n : ℕ) :
    (append p v n).2 i = p.2 i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change store _ (append p v n).1 (v n) i = _
    rw [store_other _ _ (by rw [count]; omega : i ≠ (append p v n).1)]
    exact ih

theorem new (p : Chunk Y) (v : ℕ → Y) {i n : ℕ} (u : i < n) :
    (append p v n).2 (p.1+i) = v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (append p v n).2 (append p v n).1 (v n) (p.1+i) = _
    rw [count]
    rcases (Nat.le_of_lt_succ u).eq_or_lt with rfl|h
    · exact store_same _ _ _
    · rw [store_other _ _ (by omega : p.1+i ≠ p.1+n)]
      exact ih h

@[simp] theorem width_zero (l : ℕ → ℕ) : width l 0 = 0 := by simp [width]

theorem more (l : ℕ → ℕ) (n : ℕ) : width l (n+1) = width l n + l n :=
  sum_range_succ l n

theorem monotone (l : ℕ → ℕ) : Monotone (width l) :=
  monotone_nat_of_le_succ fun i => by rw [more]; omega

theorem number (y : Y) (l : ℕ → ℕ) (f : ℕ → ℕ → Y) (n : ℕ) :
    (cat y l f n).1 = width l n := by
  induction n with
  | zero => exact (width_zero _).symm
  | succ n ih =>
    change (append (cat y l f n) (f n) (l n)).1 = _
    rw [count,ih,more]

theorem before (u : k < n) (h : i < l k) : idAt l k i < width l n := by
  apply lt_of_lt_of_le _ (monotone l (show k+1 ≤ n from u))
  rw [more,idAt]
  omega

theorem onto (h : i < width l n) : ∃ k < n, ∃ j < l k, idAt l k j = i := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [more] at h
    by_cases g : i < width l n
    · obtain ⟨k,b,m,w⟩ := ih g
      exact ⟨k,by omega,m,w⟩
    · exact ⟨n,by omega,i-width l n,by omega,by unfold idAt;omega⟩

theorem entry (y : Y) (f : ℕ → ℕ → Y) (u : k < n) (h : i < l k) :
    (cat y l f n).2 (idAt l k i) = f k i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (append (cat y l f n) (f n) (l n)).2 _ = _
    rcases (Nat.le_of_lt_succ u).eq_or_lt with rfl|t
    · rw [idAt,← number y l f];exact new _ _ h
    · rw [old _ _ (by rw [number];exact before t h)]
      exact ih t

end

/-! A sum, not a maximum times the group count, pays for every
inner loop, including all writes and scalar tests. -/
section
variable {F X Y : Type} [Field F] [DecidableEq F]
  {i j k m n : ℕ} {p : Chunk Y} {v : ℕ → Y}
  {l : ℕ → ℕ} {f : ℕ → ℕ → Y} {y : Y}
variable {I : Type*} {U : I → ℝ}

theorem paid {n : X → ℕ} {l : X × ℕ → ℕ} {y : X → Y} {f : (X × ℕ) × ℕ → Y}
    (hn : Fixed F n) (hl : Fixed F l) (hy : Fixed F y) (hf : Fixed F f)
    (a : I → X) (h : Budget U) (c : ℕ) (bound : ∀ i, (n (a i):ℝ) +
      (width (fun j => l (a i,j)) (n (a i)):ℝ) ≤ c * U i) :
    Paid F a (fun i => cat (y (a i)) (fun j => l (a i,j)) (fun j m => f ((a i,j),m)) (n (a i)))
      U := by
  let cost := fun i j => 1+(l (a i,j):ℝ)
  let count := fun i => n (a i)
  have le (i j) : 1 ≤ cost i j := by simp [cost]
  have size (i) : ∑ j ∈ range (count i), cost i j ≤ c*U i := by
    simpa [cost,sum_add_distrib,width,count] using bound i
  let s := fun i => cat (y (a i)) (fun j => l (a i,j)) (fun j m => f ((a i,j),m))
  apply Paid.amortized (s := s) h (fun i j _ => le i j) c size (hn.paid a h)
    (((Fixed.num 0).pair hy.empty).paid a h)
  let R := (X × ℕ) × Chunk Y
  have x := Fixed.var (F := F) (X := R)
  have b := Fixed.var (F := F) (X := (R × ℕ) × Chunk Y)
  have item := (b.fst.fst.fst.pair b.fst.snd).seq hf
  have body := (b.snd.fst.inc (.num 1)).pair (b.snd.snd.put b.snd.fst item)
  exact (x.fst.seq hl).payScan x.snd body
    (fun j : Tick count => ((a j.1,j.2.val),s j.1 j.2.val))
    (show Budget (fun j : Tick count => cost j.1 j.2.val) from fun _ => le _ _)
    (fun j => le_add_of_nonneg_left zero_le_one)

end

end NR53.Concat
