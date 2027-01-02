import NR15.Root.Loaded

/-! Only records with pending demands or marked leaders need cash.
Copying a lighter record spends one doubling credit per old demand. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run NR15.Run.Forest Finset
variable {I : Type} [Fintype I] [DecidableEq I] {e : I → ℕ}
  {k l u m n : ℕ} {r : Mem ℕ} {w : World} {g : Report}
  {x : Desk} {f : Mem ℕ} {a b : Cell}

def ticks (n : ℕ) := logFactor n + 1
def depth (n s : ℕ) := ticks n - Nat.log 2 s
def busy (a : Cell) := if a.1 = true ∧ 0 < a.2.2.1 then 16 else 0
def credit (n : ℕ) (f : Mem ℕ) (s : ℕ) (a : Cell) :=
  busy a + a.2.2.1 * depth n s + f a.2.1

theorem depth_pos (m : k ≤ n) : 0 < depth n k := by
  have u := Nat.log_mono_right (b:=2) (by omega : k ≤ n+2)
  unfold depth ticks logFactor
  omega

theorem depth_weaker (b : k ≤ l) (n : ℕ) : depth n l ≤ depth n k :=
  Nat.sub_le_sub_left (Nat.log_mono_right b) _

theorem depth_save (h : 0 < l) (p : l ≤ k) (v : k+l ≤ n) :
    depth n (k+l) + 1 ≤ depth n l := by
  have u := Nat.log_mono_right (b:=2) (by omega : l*2 ≤ k+l)
  rw [Nat.log_mul_base (by decide) h.ne'] at u
  have q := depth_pos v
  unfold depth at *
  omega

theorem trimCredit (h : 0 < a.2.2.1) (v : k ≤ n) :
    credit n f k a.trim + 1 ≤ credit n f k a := by
  have y := depth_pos v
  have g : (a.2.2.1-1) * depth n k + depth n k = a.2.2.1 * depth n k := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel h]
  have c : busy a.trim ≤ busy a := by
    by_cases b : a.1 = true
    · simp [busy,Cell.trim,Stack.pop,b,h]; split <;> decide
    simp [busy,Cell.trim,b]
  unfold credit
  change busy a.trim + (a.2.2.1-1)*depth n k + f a.2.1 + 1 ≤ _
  omega

theorem killCredit (d : a.1 = true) (h : 0 < a.2.2.1) (k n : ℕ) (f : Mem ℕ) :
    credit n f k a.kill + 16 = credit n f k a := by
  simp [credit,Cell.kill,busy,d,h,add_comm,add_left_comm]

def lost (a b : Cell) := if a.2.1 = 0 then 0 else b.2.1

theorem saved (f : Mem ℕ) (a b : Cell) :
    f (Cell.head a.2.1 b.2.1) + f (lost a b) = f a.2.1 + f b.2.1 := by
  unfold Cell.head lost
  split <;> simp_all [add_comm]

theorem weldCredit (h : 0 < l) (p : l ≤ k) (v : k+l ≤ n) (a₀ : a.1 = true)
    (b₀ : b.1 = true) (u : 0 < a.2.2.1) (d : 0 < b.2.2.1) (f : Mem ℕ) (g : Report) :
    credit n f (k+l) (Cell.combine a b g) + 16 + b.2.2.1 + f (lost a b) ≤
      credit n f k a + credit n f l b + g.2.1 * ticks n := by
  have f₁ : busy a = 16 := by simp [busy,a₀,u]
  have f₂ : busy b = 16 := by simp [busy,b₀,d]
  have f₃ : busy (Cell.combine a b g) ≤ 16 := by unfold busy; split <;> omega
  have x := Nat.mul_le_mul_left a.2.2.1 (depth_weaker (Nat.le_add_right k l) n)
  have y := Nat.mul_le_mul_left b.2.2.1 (depth_save h p v)
  rw [Nat.mul_add,Nat.mul_one] at y
  have z := Nat.mul_le_mul_left g.2.1 (show depth n (k+l) ≤ ticks n from Nat.sub_le _ _)
  have w := saved f a b
  unfold credit
  rw [Cell.comb_len,Nat.add_mul,Nat.add_mul]
  change _ + _ + f (Cell.head a.2.1 b.2.1) + _ + _ + _ ≤ _
  omega

def roots (e : I → ℕ) (r : Mem ℕ) := (names e).filter (fun i => r i = i)

@[simp] theorem mem_roots : k ∈ roots e r ↔ root e r k := by simp [root,roots]

def vault (n : ℕ) (f : Mem ℕ) (e : I → ℕ) (r : Mem ℕ) (x : Desk) :=
  ∑ k ∈ roots e r, credit n f (size x.1 k) (x.2 k)

theorem vault_edit (d : root e r k) (n : ℕ) (f : Mem ℕ) (x : Desk) (y : Cell) :
    vault n f e r (x.edit k y) + credit n f (size x.1 k) (x.2 k) =
      vault n f e r x + credit n f (size x.1 k) y := by
  have b := mem_roots.mpr d
  unfold vault
  rw [← sum_erase_add _ _ b,← sum_erase_add _ (fun i => credit n f (size x.1 i) (x.2 i)) b]
  simp only [Desk.edit,store_same]
  have t : (∑ i ∈ (roots e r).erase k, credit n f (size x.1 i) (store x.2 k y i)) =
      (∑ i ∈ (roots e r).erase k, credit n f (size x.1 i) (x.2 i)) :=
    sum_congr rfl fun _ m => by rw [store_other _ _ (mem_erase.mp m).1]
  omega

end NR15.Root.DNS
