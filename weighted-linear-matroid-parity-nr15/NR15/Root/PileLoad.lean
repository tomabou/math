import NR15.Root.PileAdd

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pile
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display
variable {F : Type} [Field F] [DecidableEq F] {X : Type}
  {i j k a b t l m n : ℕ} {Y Z : Cards F} {B C : Gate.Board}
  {T U V W : Finset ℕ} {g : ℕ → ℕ} {s q : Stack}

variable {d : Deck}


def extend (d : Deck) (a n : ℕ) (g : ℕ → ℕ) (enable : Mem Bool) : Deck :=
  scan d (fun i y => if enable (a+i) then put y (g (a+i)) (a+i) else y) n

theorem quick_extend :
    Quick F (fun x : Deck × ℕ × ℕ × Mem ℕ × Mem Bool => x.2.2.1)
      (fun x => extend x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let X := Deck × ℕ × ℕ × Mem ℕ × Mem Bool
  let step := fun x : (X × ℕ) × Deck =>
    let i := x.1.1.2.1+x.1.2
    if x.1.1.2.2.2.2 i then put x.2 (x.1.1.2.2.2.1 i) i else x.2
  exact Quick.loop (s:=fun x n => extend x.1 x.2.1 n x.2.2.2.1 x.2.2.2.2)
    (n:=fun x : X => x.2.2.1) (b:=fun x : X => x.2.2.1) (F:=F) (r:=step) (d:=fun _ => 0)
    (by circuit) (Quick.fixed _ (by circuit)) (Quick.fixed _ (by unfold step; circuit))
    (fun _ _ _ => rfl) (fun _ => by simp)

variable {enable : Mem Bool}

def used (a n : ℕ) (p : Mem Bool) := (Ico a (a+n)).filter (fun i => p i)

theorem in_used : i ∈ used a n enable ↔ a ≤ i ∧ i < a+n ∧ enable i := by
  simp only [used,mem_filter,mem_Ico,and_assoc]

theorem used_succ :
    used a (n+1) enable = if enable (a+n) then insert (a+n) (used a n enable)
      else used a n enable := by
  have e : Ico a (a+(n+1)) = insert (a+n) (Ico a (a+n)) := by
    ext; rw [mem_insert,mem_Ico,mem_Ico];omega
  rw [used,e,filter_insert];rfl

theorem Stored.extend (w : Stored d g T)
    (x : ∀ i ∈ T, i < a)
    (y : ∀ i ∈ T ∪ used a n enable, ∀ j ∈ T ∪ used a n enable, i ≤ j → g i ≤ g j) :
    Stored (Pile.extend d a n g enable) g (T ∪ used a n enable) := by
  induction n with
  | zero =>
    rw [show used a 0 enable = ∅ by simp [used],union_empty];exact w
  | succ n ih =>
    have h : T ∪ used a n enable ⊆ T ∪ used a (n+1) enable := by
      refine union_subset_union (Subset.refl _) ?_
      intro i d
      obtain ⟨p,q,r⟩ := in_used.mp d
      exact in_used.mpr ⟨p,by omega,r⟩
    have u := ih (fun i p j q => y i (h p) j (h q))
    change Stored (if enable (a+n) then put (Pile.extend d a n g enable) (g (a+n)) (a+n)
      else Pile.extend d a n g enable) g _
    rw [used_succ]
    split
    next p =>
      rw [union_insert]
      have q (i) (d : i ∈ T ∪ used a n enable) : i < a+n := by
        rcases mem_union.mp d with c|c
        · exact (x i c).trans_le (Nat.le_add_right _ _)
        exact (in_used.mp c).2.1
      exact u.add q (fun i d => y _ (h d) _ (mem_union_right _ (in_used.mpr
        ⟨Nat.le_add_right _ _,by omega,p⟩)) (q _ d).le)
    exact u

end NR15.Root.Pile
