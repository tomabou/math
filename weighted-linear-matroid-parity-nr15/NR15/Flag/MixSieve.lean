import NR15.Flag.MixGather
/-! A single pass through tagged addresses both filters them
and removes duplicates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Root.DNS
variable {A B D : Ids} {x : ι → Ids}


def tag (i : ℕ) (b : Bool) := 2*i + if b then 1 else 0
def accepts (c : Bool) (z : ℕ) := c = false ∨ z % 2 = 1
def sift (c : Bool) (A : Ids) : ℕ → Bin :=
  NR53.scan empty (fun i r =>
    if accepts c (A.2 i) then insertAt r (A.2 i / 2) else r)
def sifted (c : Bool) (A : Ids) := (sift c A A.1).1
def classify (A : Ids) : Shelf := (sifted false A,sifted true A)

theorem sift_correct : good (sift c A n) ∧
    ∀ i, i ∈ Tile.names (sift c A n).1 ↔
      ∃ k < n, accepts c (A.2 k) ∧ A.2 k / 2 = i := by
  induction n with
  | zero =>
    refine ⟨empty_good,?_⟩
    intro i
    simp [sift,NR53.scan,empty,Tile.names]
  | succ n ih =>
    rw [show sift c A (n+1) =
      (if accepts c (A.2 n) then insertAt (sift c A n) (A.2 n / 2) else sift c A n) from rfl]
    by_cases p : accepts c (A.2 n)
    · simp only [if_pos p]
      refine ⟨ih.1.next _,?_⟩
      intro i
      rw [ih.1.insert_names,mem_insert,ih.2]
      constructor
      · rintro (e|⟨k,m,g⟩)
        · exact ⟨n,by omega,p,e.symm⟩
        exact ⟨k,by omega,g⟩
      rintro ⟨k,m,g,e⟩
      rcases (Nat.le_of_lt_succ m).eq_or_lt with rfl|h
      · exact .inl e.symm
      exact .inr ⟨k,h,g,e⟩
    simp only [if_neg p]
    refine ⟨ih.1,?_⟩
    intro i
    rw [ih.2]
    constructor
    · rintro ⟨k,m,g⟩; exact ⟨k,by omega,g⟩
    rintro ⟨k,m,g,e⟩
    exact ⟨k,lt_of_le_of_ne (Nat.le_of_lt_succ m) (by rintro rfl; contradiction),g,e⟩

theorem classify_get : get (classify A) c = sifted c A := by cases c <;> rfl

theorem classify_orderly : Orderly (classify A) := by
  intro c
  rw [classify_get]
  exact (sift_correct (c:=c) (A:=A) (n:=A.1)).1.1

theorem classify_member :
    member (classify A) c i ↔ ∃ k ∈ Tile.names A, accepts c k ∧ k / 2 = i := by
  rw [member,classify_get,sifted,(sift_correct (c:=c) (A:=A) (n:=A.1)).2]
  constructor
  · rintro ⟨k,m,h⟩
    exact ⟨_,mem_image.mpr ⟨k,mem_range.mpr m,rfl⟩,h⟩
  rintro ⟨k,m,h⟩
  obtain ⟨j,u,rfl⟩ := mem_image.mp m
  exact ⟨j,mem_range.mp u,h⟩

theorem decode (d : Bool) :
    accepts c (tag i d) ∧ tag i d / 2 = j ↔ (c = false ∨ d = true) ∧ i = j := by
  unfold accepts tag
  cases d <;> simp <;> omega

theorem sifted_paid (c : Bool) (h₀ : Budget T) (w : ∀ i, ((x i).1:ℝ) ≤ T i) :
    Paid F x (sifted c ∘ x) T := by
  have f : Fixed F (fun s : (Ids × ℕ) × Bin =>
      if accepts c (s.1.1.2 s.1.2) then insertAt s.2 (s.1.1.2 s.1.2 / 2) else s.2) := by
    cases c <;> simp only [accepts,Bool.false_eq_true,Bool.true_eq_false,true_or,
      false_or,ite_true] <;> circuit
  exact (payScan Fixed.var.fst (show Fixed F (fun _ : Ids => empty) by circuit) f h₀ w).fst

theorem classify_paid (h₀ : Budget T) (w : ∀ i, ((x i).1:ℝ) ≤ T i) :
    Paid F x (classify ∘ x) T :=
  (sifted_paid false h₀ w).pair (sifted_paid true h₀ w)

end NR15.Flag.Aux.Mix
