import NR15.Canopy.Merge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canopy

open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader.Collect
open NR53.Branched NR53.Wedge NR53.Repair.Actual Old
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Fin m} {L : ℕ → Set (Fin n)} {J : ℕ → Set (Fin m)}
  {e : Fin m ↪ Fin n} {U V : Set (Fin n)}
open NR53.Phys.Reader
open NR53.Phys.Reader.Collect


theorem build (w : z.1.1.1 = n) (t : ℕ) (f : Replace.Packet F) :
    Progress n z f (walk t z f).1 := by
  induction t generalizing z f with
  | zero => exact Progress.skip _ _ _
  | succ t ih =>
    cases g : pending z with
    | false =>
      rw [Collect.done g]
      exact Progress.skip _ _ _
    | true =>
      rw [Collect.step g]
      exact Progress.go w g (ih (z:=kids z) w _) (ih (z:=tail z) w _)

theorem collected (w : z.1.1.1 = n) :
    Seq (Old.area n (Collect.extract z)) 0 (Collect.extract z).1 :=
  ((build w (Roll.depth z+1) (Collect.start z)).2 _ (.refl _)).2

theorem Seq.nested (v : Seq L r s) (a : r ≤ k) (b : k ≤ l) (c : l < s)
    (x : i ∈ L k) (y : i ∈ L l) : L k ⊆ L l := by
  rcases b.eq_or_lt with rfl|b
  · exact Set.Subset.rfl
  rcases v k l a b c with e|⟨_,_,_,h,j,_⟩
  · exact e
  exact False.elim (Set.disjoint_left.mp j (h x) y)

theorem Seq.branch (v : Seq L r s) (a : r ≤ k) (b : k < l) (c : l < s)
    (x : i ∈ L k) (y : j ∈ L l) (u : Disjoint (L k) (L l)) :
    ∃ o, k ≤ o ∧ o < s ∧ i ∈ L o ∧ j ∉ L o ∧ ∃ m ∈ L o, ∀ m' ∈ L l, m' < m := by
  rcases v k l a b c with e|⟨o,d,f,h,g,q⟩
  · exact False.elim (Set.disjoint_left.mp u x (e x))
  exact ⟨o,d,f.trans c,h x,fun z => Set.disjoint_left.mp g z y,q⟩


end NR15.Canopy
