import NR15.Flag.MixBag
import NR15.Flag.MixTwo
/-! Distinct union and pointwise union of mixed shelves. -/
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


def together (A B : Ids) := (collect (collect empty A) B).1

theorem together_names :
    Tile.names (together A B) = Tile.names A ∪ Tile.names B := by
  rw [together,collect_names (show good (collect empty A) from (empty_good.scan A A.1).1),collect_names empty_good]
  simp [empty,Tile.names]

theorem together_simple : simple (together A B) :=
  ((empty_good.scan A A.1).1.scan B B.1).1.1

theorem together_size :
    (together A B).1 ≤ A.1 + B.1 := by
  rw [← together_simple.card,together_names]
  exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans_eq (card_range _))
    (card_image_le.trans_eq (card_range _)))

def union (a b : Shelf) := (together a.1 b.1,together a.2 b.2)

variable {P P' Q Q' R R' : Reg F N} {a b d : Shelf}
    {B : Form F N} {G H : Grid F} {u v : Fin N → F}

theorem at_union : get (union a b) c = together (get a c) (get b c) := by
  cases c <;> rfl

theorem union_mem : member (union a b) c i ↔ member a c i ∨ member b c i := by
  rw [member,at_union,together_names,mem_union]
  rfl

theorem Records.union (h₀ : Records a P) (h₁ : Records b Q) :
    Records (Mix.union a b) (P ⊔ Q) := by
  intro c i
  rw [union_mem,h₀,h₁,← exists_or]
  rfl

theorem union_orderly : Orderly (union a b) := by
  intro c
  rw [at_union]
  exact together_simple

theorem unique_paid (h₀ : Budget T) (w : ∀ i, ((x i).1:ℝ) ≤ T i) :
    Paid F x (unique ∘ x) T := by
  exact (payScan (Fixed.var (F:=F)).fst
    (show Fixed F (fun _ : Ids => empty) by circuit)
    (show Fixed F (fun s : (Ids × ℕ) × Bin =>
      insertAt s.2 (s.1.1.2 s.1.2)) by circuit) h₀ w).fst

theorem together_paid {y : ι → Ids} (h₀ : Budget T) (w : ∀ i, ((x i).1:ℝ) ≤ T i)
    (v : ∀ i, ((y i).1:ℝ) ≤ T i) :
    Paid F (fun i => (x i,y i)) (fun i => together (x i) (y i)) T := by
  have m : Paid F x (fun i => collect empty (x i)) T :=
    payScan Fixed.var.fst
      (show Fixed F (fun _ : Ids => empty) by circuit)
      (show Fixed F (fun s : (Ids × ℕ) × Bin =>
        insertAt s.2 (s.1.1.2 s.1.2)) by circuit) h₀ w
  have p := (Fixed.var (X:=Ids × Ids) (F:=F)).paid (fun i => (x i,y i)) h₀
  have q : Paid F (fun i => (collect empty (x i),y i))
      (fun i => collect (collect empty (x i)) (y i)) T :=
    payScan Fixed.var.snd.fst Fixed.var.fst
      (show Fixed F (fun s : ((Bin × Ids) × ℕ) × Bin =>
        insertAt s.2 (s.1.1.2.2 s.1.2)) by circuit) h₀ v
  exact ((p.fst.seq m).pair p.snd).seq q.fst

end NR15.Flag.Aux.Mix
