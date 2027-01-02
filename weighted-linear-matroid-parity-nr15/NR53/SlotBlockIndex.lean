import NR53.TournamentPaid

/-! Aligned binary blocks. Logical membership is given by a single quotient, including at the leaf level. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree
open Finset
variable {S T U V : Finset ℕ} {a b c d e f g h i j k l m n p q r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}

def idx (a h : ℕ) := a/2^h
def block (S : Finset ℕ) (h i : ℕ) := S.filter fun a => idx a h = i
def base (h i : ℕ) := i*2^h

@[simp] theorem idx_zero (a : ℕ) : idx a 0 = a := by simp [idx]
@[simp] theorem mem_block : a ∈ block S h i ↔ a ∈ S ∧ idx a h = i :=
  mem_filter

theorem block_sub (S : Finset ℕ) (h i : ℕ) : block S h i ⊆ S := filter_subset .. 

theorem idx_iff : idx a h = i ↔ base h i ≤ a ∧ a < base h i+2^h := by
  have g : 0 < 2^h := by positivity
  unfold idx base
  rw [← Nat.le_div_iff_mul_le g,← Nat.succ_mul,← Nat.div_lt_iff_lt_mul g]
  omega

theorem zone_iff : a ∈ PriorityTree.zone h i ↔ idx a h = i := by
  rw [PriorityTree.zone,mem_Ico,idx_iff,base,Nat.succ_mul]

theorem idx_add (a h k : ℕ) : idx a (h+k) = idx (idx a h) k := by
  simp only [idx,Nat.div_div_eq_div_mul,pow_add]

theorem parent_idx (l : h ≤ k) (e : idx a h = idx b h) : idx a k = idx b k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [idx_add,idx_add,e]

theorem idx_mono (h : ℕ) (p : a ≤ b) : idx a h ≤ idx b h :=
  Nat.div_le_div_right p

theorem idx_small (h : ℕ) : idx a h ≤ a := Nat.div_le_self _ _

theorem above_root (l : a < 2^H) (e : H ≤ h) : idx a h = 0 :=
  Nat.div_eq_of_lt (l.trans_le (Nat.pow_le_pow_right (by decide) e))

theorem block_along (l : h ≤ k) (a : ℕ) :
    block S h (idx a h) ⊆ block S k (idx a k) := by
  intro j t
  obtain ⟨u,v⟩ := mem_block.mp t
  exact mem_block.mpr ⟨u,parent_idx l v⟩

/-! Prefix counts and order statistics respect the split between the two children. -/
def before (S : Finset ℕ) (a : ℕ) := #(S.filter (fun z => z < a))

theorem split (S : Finset ℕ) (h i : ℕ) :
    block S (h+1) i = block S h (2*i) ∪ block S h (2*i+1) := by
  ext a
  simp only [mem_block,mem_union,← zone_iff,(PriorityTree.split_zone h i).1]
  tauto

theorem disjoint (S : Finset ℕ) (h i : ℕ) :
    Disjoint (block S h (2*i)) (block S h (2*i+1)) := by
  rw [disjoint_left]
  intro a l r
  have m := (mem_block.mp l).2
  have k := (mem_block.mp r).2
  omega

theorem before_left (S : Finset ℕ) (l : idx a h = 2*i) :
    before (block S (h+1) i) a = before (block S h (2*i)) a := by
  rw [before,before,split,filter_union,filter_false_of_mem (s:=block S h (2*i+1)),union_empty]
  intro b t w
  have d := idx_mono h w.le
  rw [(mem_block.mp t).2,l] at d
  omega

theorem before_right (S : Finset ℕ) (l : idx a h = 2*i+1) :
    before (block S (h+1) i) a = #(block S h (2*i)) + before (block S h (2*i+1)) a := by
  have e : (block S h (2*i)).filter (fun b => b < a) = block S h (2*i) := by
    apply filter_true_of_mem
    intro b u
    by_contra! r
    have d := idx_mono h r
    rw [(mem_block.mp u).2,l] at d
    omega
  rw [before,before,split,filter_union,e,
    card_union_of_disjoint ((disjoint ..).mono_right (filter_subset ..))]

theorem before_leaf (S : Finset ℕ) (a : ℕ) : before (block S 0 a) a = 0 := by
  simp only [before,card_eq_zero]
  refine filter_false_of_mem fun j h => ?_
  rw [← idx_zero j,(mem_block.mp h).2];omega

end NR53.OrderTree
