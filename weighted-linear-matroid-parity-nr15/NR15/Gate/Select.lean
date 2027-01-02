import NR15.Gate.Update
import NR15.Run.Array
import NR15.Run.Circuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j p q r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool} {z : ℕ × Mem ℕ}

abbrev ListId := ℕ × Mem ℕ
def beginIds : ListId := (0,fun _ => 0)
def push (a : ListId) (i : ℕ) := (a.1+1,store a.2 a.1 i)
def extract (f : ℕ → Bool) : ℕ → ListId
  | 0 => beginIds
  | n+1 => if f n then push (extract f n) n else extract f n

namespace Entries
theorem empty : Entries ∅ beginIds := ⟨rfl,by simp [beginIds],by simp [beginIds]⟩

theorem atIndex (h : Entries P z) (a : i < z.1) : z.2 i ∈ P := (h.mem _).mpr ⟨i,a,rfl⟩

theorem add (h : Entries P z) (l : ∀ i ∈ P, i < j) : Entries (insert j P) (push z j) := by
  have p (i : ℕ) (u : i < z.1) : (push z j).2 i = z.2 i := store_other _ _ u.ne
  have a : (push z j).2 z.1 = j := store_same ..
  refine ⟨by rw [card_insert_of_notMem (fun v => (lt_irrefl _) (l j v)),h.card];rfl,?_,?_⟩
  · intro i
    rw [mem_insert,h.mem]
    constructor
    · rintro (rfl | ⟨k,t,rfl⟩)
      · exact ⟨z.1,Nat.lt_succ_self _,a⟩
      exact ⟨k,Nat.lt_succ_of_lt t,p k t⟩
    rintro ⟨k,hk,rfl⟩
    rcases Nat.lt_succ_iff.mp hk |>.eq_or_lt with rfl|v
    · exact Or.inl a
    exact Or.inr ⟨_,v,(p _ v).symm⟩
  intro a₁ b₁ t w
  have d := Nat.lt_succ_iff.mp w
  rw [p a₁ (t.trans_le d)]
  rcases d.eq_or_lt with rfl|v
  · rw [a];exact l _ (h.atIndex t)
  rw [p b₁ v]
  exact h.order _ _ t v

theorem count (h : Entries P z) (a : ∀ i ∈ P, i < n) : z.1 ≤ n := by
  rw [← h.card]
  exact (card_le_card (show P ⊆ range n from fun _ v => mem_range.mpr (a _ v))).trans_eq
    (card_range _)

end Entries

theorem extracted (f : ℕ → Bool) (n : ℕ) :
    Entries ((range n).filter (fun i => f i)) (extract f n) := by
  induction n with
  | zero => simpa [extract] using Entries.empty
  | succ n ih =>
    rw [range_add_one,filter_insert,extract]
    split
    · exact ih.add fun _ h => mem_range.mp (mem_filter.mp h).1
    exact ih

theorem extract_spec (h : ∀ i, i ∈ P ↔ i < n ∧ f i = true) : Entries P (extract f n) := by
  rw [show P = (range n).filter fun i => f i from by ext i; simp [h]]
  exact extracted f n

theorem quick_extract {n : X → ℕ} {g : X × ℕ → Bool} (c : Fixed F n) (a : Fixed F g) :
    Quick F n (fun x => extract (fun i => g (x,i)) (n x)) := by
  refine Quick.loop (s:=fun x => extract (fun i => g (x,i))) (d:=fun _ => 0)
    (r:=fun y => if g y.1 then push y.2 y.1.2 else y.2)
    c (Quick.fixed _ ?_) (Quick.fixed _ ?_) (fun _ _ _ => rfl) (by simp)
  · simp only [extract,beginIds];circuit
  unfold push
  have f₁ := Fixed.var (F:=F) (X:=(X × ℕ) × ListId)
  exact (f₁.fst.seq a).branch (by circuit) f₁.snd


end NR15.Gate
