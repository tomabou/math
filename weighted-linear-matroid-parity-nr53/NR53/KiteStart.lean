import NR53.RackInit
import NR53.MagpieCode
import NR53.VergePaint

/-! Initialize invertible group tables and rows grouped by side from the same key vector. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Finset Front Reserve.Bundle
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k n m r s t b : ℕ} {x : I → X} {d e : Ids} {q : Mem Bool}
  {f g : ℕ → Bool} {a : (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {B : I → Index} {D : I → Ids} {S : I → Shelf}
  {v : Mem ℕ} {A : I → (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {P Q : I → ℕ → Bool} {K : I → ℕ}
open OrderTree
variable {y : Bins} {j₀ : ℕ} {b₀ b₁ : Filing} {Z : I → Bins} {F₀ F₁ : I → Filing}
variable {N M : I → ℕ} {B₀ : I → Mem ℕ} {G : I → Log.Book}

def fileFrom (n : ℕ) (b : Mem ℕ) : Filing := (b,initRegister n b)

theorem fileFrom_exact (n : ℕ) (b : Mem ℕ) : Grouped n (fileFrom n b) :=
  ⟨blank_editable.updated true _ _,init_hit n b⟩

def sidesFrom (n m : ℕ) (b : Mem ℕ) := tab 0 n (sideKey m b)

theorem sidesFrom_eq (b : Mem ℕ) (m : ℕ) (v : i < n) :
    sidesFrom n m b i = sideSlot (b i) (decide (i < m)) := tab_in _ _ v

theorem paid_fileFrom (b : Paid F x B₀ T) (k : Paid F x N T)
    (h : Budget T) (l : ∀ i, (N i:ℝ) ≤ T i) :
    Paid F x (fun i => fileFrom (N i) (B₀ i)) T :=
  b.pair (paid_initRegister b k h l)

theorem paid_sidesFrom (b : Paid F x B₀ T) (k : Paid F x N T) (r : Paid F x M T)
    (h : Budget T) (l : ∀ i, (N i:ℝ) ≤ T i) :
    Paid F x (fun i => sidesFrom (N i) (M i) (B₀ i)) T := by
  apply (k.pair (r.pair b)).seq
  have a := Fixed.var (F:=F) (X:=(ℕ × ℕ × Mem ℕ) × ℕ)
  exact Fixed.left.payTab (.num 0) (fixed_sideKey a.fst.snd.fst a.fst.snd.snd a.snd) _ h l

/-! Initialize passive membership using the actual active bits of the paid order tree. -/
def firstSides (n m : ℕ) (b : Mem ℕ) (g : Log.Book) : SortedSides :=
  let a := fileFrom n (sidesFrom n m b)
  (a,refresh (fileFrom n b) g a (Reserve.base,Reserve.base) (serial n))

def firstRoster (n m : ℕ) (b : Mem ℕ) (g : Log.Book) :=
  ((fileFrom n b,firstSides n m b g),pageStart n (fileFrom n b))

theorem paid_firstRoster (b : Paid F x B₀ T) (k : Paid F x N T)
    (r : Paid F x M T) (v : Paid F x G T)
    (h : Budget T) (l : ∀ i, (N i:ℝ) ≤ T i) :
    Paid F x (fun i => firstRoster (N i) (M i) (B₀ i) (G i)) T := by
  have a := paid_fileFrom b k h l
  have z := paid_fileFrom (paid_sidesFrom b k r h l) k h l
  have p := paid_refresh a v z ((Reserve.fixed_base.pair Reserve.fixed_base).paid x h)
    (k.seq (paid_serial h l)) h l
  exact (a.pair (z.pair p)).pair (paid_pageStart a k h l)

/-! Erase arbitrary out-of-range cells before initializing the membership invariant. -/
abbrev FirstInput := (ℕ × ℕ) × Mem ℕ × Log.Book
abbrev FirstData := (Filing × SortedSides) × Bins

def firstRun (z : FirstInput) : FirstData :=
  firstRoster z.1.1 z.1.2 (tab 0 z.1.1 z.2.1) z.2.2

theorem first_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F FirstInput FirstData) (C : ℕ), ∀ z,
      (p.run z).1 = firstRun z ∧ (p.run z).2 ≤ C*(z.1.1+1) := by
  let T := fun z : FirstInput => ((z.1.1+1:ℕ):ℝ)
  have h : Budget T := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have l (i) : ((i : FirstInput).1.1:ℝ) ≤ T i := Nat.cast_le.mpr (Nat.le_succ _)
  have q := Paid.input (a:=@id FirstInput) (F:=F) (T:=T)
  have u := Fixed.var (F:=F) (X:=FirstInput × ℕ)
  have b := Fixed.var.fst.fst.payTab (.num 0) (u.fst.snd.fst.get u.snd) id h l
  obtain ⟨p,C,v⟩ := paid_firstRoster b q.fst.fst q.fst.snd q.snd.snd h l
  refine ⟨p,C,fun z => ⟨(v z).1,?_⟩⟩
  have e : ((p.run z).2:ℝ) ≤ (C:ℝ)*((z.1.1+1:ℕ):ℝ) := (v z).2
  exact_mod_cast e

end NR53.Reserve.Strand
