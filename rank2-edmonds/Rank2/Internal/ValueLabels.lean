import Rank2.Internal.ValueMarks

/-! Updating the extra index tables costs linear work at a row split. No
permutation or compacted row list is taken as an uncharged branch label. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Matrix Elim Code Run

abbrev Positions (I J : Type) := Both (Table I Index) (Table J Index)
abbrev Ticket (I J : Type) := Both (Answer I J) (Both (Positions I J) Scalar)
abbrev Collect (I J : Type) := Code (Mat I J) (Ticket I J)
abbrev Halfway (I J : Type) := Both (Mat (I ⊕ I) J) (Ticket I J)
abbrev Joined (I J : Type) := Both (Halfway I J) (Ticket I J)

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] [DecidableEq K]
  {h : K → ℕ} {x : Joined I J K}

def rankFirst : Code (Joined I J) Index := .seq .fst (.seq .snd (.seq .fst .fst))

def firstRows : Code (Joined I J) (Table I Index) :=
  .seq .fst (.seq .snd (.seq .snd (.seq .fst .fst)))

def nextRows : Code (Joined I J) (Table I Index) :=
  .seq .snd (.seq .snd (.seq .fst .fst))

def firstCols : Code (Joined I J) (Table J Index) :=
  .seq .fst (.seq .snd (.seq .snd (.seq .fst .snd)))

def nextCols : Code (Joined I J) (Table J Index) :=
  .seq .snd (.seq .snd (.seq .fst .snd))

def mergeRows : Code (Joined I J) (Table (I ⊕ I) Index) :=
  .tab (Sum.elim (fun i => firstRows.atIdx i) (fun i =>
    .cond (.le (nextRows.atIdx i) (.number 0)) (.number 0)
      (.plus rankFirst (nextRows.atIdx i))))

def mergeCols : Code (Joined I J) (Table J Index) :=
  .tab fun j => .cond (.le (nextCols.atIdx j) (.number 0)) (firstCols.atIdx j)
    (.plus rankFirst (nextCols.atIdx j))

def forward : Code (Joined I J) (Positions (I ⊕ I) J) :=
  .pair mergeRows mergeCols

omit [Fintype J] in
theorem rows_ok (x : Joined I J K) :
    Meets (mergeRows.run h x)
      (along x.1.2.1.1 x.1.2.2.1.1 x.2.2.1.1) (Fintype.card (I ⊕ I) * (8+2)) 0 := by
  apply Code.tab_meets
  rintro (i|i)
  · exact ⟨rfl,by change 2 ≤ 8; decide,le_rfl⟩
  · have ht : Meets ((Code.le (nextRows.atIdx i) (.number 0)).run h x)
        (decide (x.2.2.1.1 i ≤ 0)) 4 0 := ⟨rfl,le_rfl,le_rfl⟩
    apply cond_meets (w' := 3) (b' := 0) ht
    simp only [along,Sum.elim_inr,shift,decide_eq_true_eq,Nat.le_zero]
    split
    · exact ⟨rfl,by change 1 ≤ 3; decide,le_rfl⟩
    · exact ⟨rfl,le_rfl,le_rfl⟩

omit [Fintype I] in
theorem cols_ok (x : Joined I J K) :
    Meets (mergeCols.run h x)
      (across x.1.2.1.1 x.1.2.2.1.2 x.2.2.1.2) (Fintype.card J * (8+2)) 0 := by
  apply Code.tab_meets
  intro j
  have ht : Meets ((Code.le (nextCols.atIdx j) (.number 0)).run h x)
      (decide (x.2.2.1.2 j ≤ 0)) 4 0 := ⟨rfl,le_rfl,le_rfl⟩
  apply cond_meets (w' := 3) (b' := 0) ht
  simp only [across,decide_eq_true_eq,Nat.le_zero]
  split
  · exact ⟨rfl,by change 2 ≤ 3; decide,le_rfl⟩
  · exact ⟨rfl,le_rfl,le_rfl⟩

theorem forward_ok {n N : ℕ} (hn : SizeOK I J n N) (x : Joined I J K) :
    Meets (forward.run h x)
      (along x.1.2.1.1 x.1.2.2.1.1 x.2.2.1.1,across x.1.2.1.1 x.1.2.2.1.2 x.2.2.1.2)
        (20*(n*n)) 0 := by
  have hi := hn.left
  have hj := hn.right
  have hsq : n ≤ n*n := Nat.le_mul_of_pos_left n hn.pos
  exact (pair_meets (rows_ok x) (cols_ok x)).weaken (by omega) le_rfl

end Rank2.Value
