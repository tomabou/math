import NR15.Tier.ZfEvent
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Log
open NR53 NR53.Repair Matrix Finset NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k j l b r : ℕ} [NeZero n]
  {i s : Fin n} {v : F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ}


variable {z : Book F} {g : Mem F}

def append (s : ℕ) (g : Mem F) (z : Book F) :=
  scan z (fun i w => push s i (g i) w)

def partCol (g : Mem F) (k : ℕ) := fun i : Fin n => if i.val < k then g i.val else 0

theorem part_next (g : Mem F) (i : Fin n) :
    partCol (n:=n) g (i.val+1) = partCol g i.val + Pi.single i (g i.val) := by
  funext j
  by_cases h : j = i
  · subst j;simp [partCol]
  have f : j.val ≠ i.val := mt Fin.ext h
  simp [partCol,Pi.single_apply,h,show j.val < i.val + 1 ↔ j.val < i.val by omega]

theorem append_product (a : Valid n z) (y : g s.val = 0) (b : k ≤ n) :
    Valid n (append s.val g z k) ∧
    product n (append s.val g z k) = product n z * changeAt s (partCol g k) := by
  induction k with
  | zero =>
    have h : partCol (n:=n) g 0 = 0 := funext fun _ => by simp [partCol]
    rw [h,change_zero,mul_one]
    exact ⟨a,rfl⟩
  | succ k ih =>
    obtain ⟨p,r⟩ := ih (Nat.le_of_succ_le b)
    let i := (⟨k,b⟩ : Fin n)
    have t : i = s → g i.val = 0 := fun e => by rw [e,y]
    change Valid n (push s.val i.val (g i.val) (append s.val g z k)) ∧
      product n (push s.val i.val (g i.val) (append s.val g z k)) =
        product n z * changeAt s (partCol g (i.val+1))
    refine ⟨p.push t,?_⟩
    rw [push_product,r,part_next,mul_assoc,change_comp]
    by_cases e : i = s
    · rw [e,y];simp
    simp [Pi.single_apply,e,Ne.symm e]

theorem push_size : (push l k v z).1 = z.1 + (if v ≠ 0 then 1 else 0) := by
  by_cases t : v = 0 <;> simp [push,t]

theorem append_size (s : ℕ) (g : Mem F) (z : Book F) (k : ℕ) :
    (append s g z k).1 = z.1 + ∑ i ∈ range k, if g i ≠ 0 then 1 else 0 := by
  induction k with
  | zero => simp [append,scan]
  | succ k ih =>
    change (push s k (g k) (append s g z k)).1 = _
    rw [push_size,ih,sum_range_succ,add_assoc]

end NR15.Log
