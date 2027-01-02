import NR15.Root.PileLoad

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


def rebuild (B : Gate.Board) (Y : Cards F) :=
  extend empty 0 (Gate.extent B) (key Y) (Gate.transit B)
def append (d : Deck) (a n : ℕ) (Y : Cards F) :=
  extend d a n (key Y) (fun _ => true)

theorem quick_rebuild :
    Quick F (fun x : Gate.Board × Cards F => Gate.extent x.1)
      (fun x => rebuild x.1 x.2) := by
  let X := Gate.Board × Cards F
  let step := fun x : (X × ℕ) × Deck =>
    let i := 0+x.1.2
    if Gate.transit x.1.1.1 i then put x.2 (key x.1.1.2 i) i else x.2
  exact Quick.loop (s:=fun x n => extend empty 0 n (key x.2) (Gate.transit x.1))
    (n:=fun x : X => Gate.extent x.1) (b:=fun x : X => Gate.extent x.1) (F:=F)
    (r:=step) (d:=fun _ => 0)
    (by circuit) (Quick.fixed _ (by circuit)) (Quick.fixed _ (by unfold step; circuit))
    (fun _ _ _ => rfl) (fun _ => by simp)

theorem quick_append :
    Quick F (fun x : Deck × ℕ × ℕ × Cards F => x.2.2.1)
      (fun x => append x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let X := Deck × ℕ × ℕ × Cards F
  let step := fun x : (X × ℕ) × Deck =>
    let i := x.1.1.2.1+x.1.2
    put x.2 (key x.1.1.2.2.2 i) i
  exact Quick.loop (s:=fun x n => extend x.1 x.2.1 n (key x.2.2.2) (fun _ => true))
    (n:=fun x : X => x.2.2.1) (b:=fun x : X => x.2.2.1) (F:=F) (r:=step) (d:=fun _ => 0)
    (by circuit) (Quick.fixed _ (by circuit)) (Quick.fixed _ (by unfold step; circuit))
    (fun _ _ _ => rfl) (fun _ => by simp)

theorem used_cols : used 0 (Gate.extent B) (Gate.transit B) = Gate.cols B := by
  ext i
  simp only [in_used,Gate.transit,Bool.and_eq_true,decide_eq_true_eq,Gate.col,Gate.row,
    Nat.zero_add,Nat.zero_le,true_and]
  tauto

theorem rebuilt (v : Layout B Y t b) : Stored (rebuild B Y) (key Y) (Gate.cols B) := by
  have a : ∅ ∪ used 0 (Gate.extent B) (Gate.transit B) = Gate.cols B := by
    rw [used_cols,empty_union]
  rw [←a]
  exact init.extend (fun _ p => (notMem_empty _ p).elim)
    (fun i p j q => v.mono _ (Gate.sub _ (a.subset p)) _ (Gate.sub _ (a.subset q)))

theorem Stored.pushed (w : Stored d (key Y) T) (v : Layout B Y t b)
    (p : T ∪ U ⊆ Gate.rows B) (x : ∀ i ∈ T, i < a) (y : U = Ico a (a+n)) :
    Stored (append d a n Y) (key Y) (T ∪ U) := by
  have c : used a n (fun _ => true) = U := by simp [y,used]
  rw [←c]
  apply w.extend x
  rw [c]
  exact fun _ i _ j => v.mono _ (p i) _ (p j)

end NR15.Root.Pile
