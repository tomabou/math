import NR15.Flag.Ragged
import NR15.Flag.PairGrid

/-! A sparse table assembled from a list of variable-sized records.
The key and value functions can be any fixed register expressions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical.Flatten
open NR53 NR15.Run NR15.Root.DNS Finset
open scoped Classical
variable {F X Y I : Type} [Field F] [DecidableEq F]
    {ι : Type} {a : ι → X} {T : ι → ℝ}
    {c : X → Ids} {d : X × ℕ → ℕ} {z : X → Y}
    {e : (X × ℕ) × ℕ → ℕ} {v : (X × ℕ) × ℕ → Y}
    {x : X} {i j p q n : ℕ}


abbrev Table (Y : Type) := Ids × Mem Y
def key (c : X → Ids) (x : X) (j : ℕ) := (x,(c x).2 j)
def initial (z : X → Y) (x : X) : Table Y := (Stack.zero,fun _ => z x)
def write (W : Table Y) (r : ℕ) (y : Y) : Table Y :=
  (Stack.push W.1 r,store W.2 r y)
def send (e : (X × ℕ) × ℕ → ℕ) (v : (X × ℕ) × ℕ → Y)
    (u : X × ℕ) (W : Table Y) :=
  scan W (fun k t => write t (e (u,k)) (v (u,k)))
def install (c : X → Ids) (d : X × ℕ → ℕ)
    (e : (X × ℕ) × ℕ → ℕ) (v : (X × ℕ) × ℕ → Y) (w : (X × ℕ) × Table Y) :=
  let u := key c w.1.1 w.1.2
  send e v u w.2 (d u)
def built (c : X → Ids) (d : X × ℕ → ℕ) (z : X → Y)
    (e : (X × ℕ) × ℕ → ℕ) (v : (X × ℕ) × ℕ → Y) :=
  inner (install c d e v) (initial z)
def table (c : X → Ids) (d : X × ℕ → ℕ) (z : X → Y)
    (e : (X × ℕ) × ℕ → ℕ) (v : (X × ℕ) × ℕ → Y) (x : X) :=
  built c d z e v x (c x).1

variable {W : Table Y} {u : X × ℕ}

theorem size_send (n : ℕ) : (send e v u W n).1.1 = W.1.1+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg Nat.succ ih

theorem size_built (n : ℕ) :
    (built c d z e v x n).1.1 = ∑ j ∈ range n, d (key c x j) := by
  induction n with
  | zero => rw [sum_range_zero]; rfl
  | succ n ih =>
    rw [sum_range_succ,← ih]
    exact size_send _

theorem hit (t : ℕ) (r : t < n) :
    e (u,t) ∈ Tile.names (send e v u W n).1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change e (u,t) ∈ Tile.names (Stack.push (send e v u W n).1 (e (u,n)))
    unfold Tile.names Stack.push
    rw [range_add_one,image_insert]
    by_cases h : t = n
    · exact mem_insert.mpr (.inl (by simp only [h,store_same]))
    obtain ⟨j,b,m⟩ := mem_image.mp (ih (by omega))
    exact mem_insert_of_mem (mem_image.mpr ⟨j,b,(store_other _ _ (mem_range.mp b).ne).trans m⟩)

theorem keep (r : p ∈ Tile.names W.1) (n : ℕ) : p ∈ Tile.names (send e v u W n).1 := by
  obtain ⟨j,t,a⟩ := mem_image.mp r
  induction n with
  | zero => exact mem_image.mpr ⟨j,t,a⟩
  | succ n ih =>
    obtain ⟨j,b,m⟩ := mem_image.mp ih
    exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp b)),
      (store_other _ _ (mem_range.mp b).ne).trans m⟩

end NR15.Flag.Numerical.Flatten

