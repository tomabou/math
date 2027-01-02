import NR15.Tier.XjWord
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Coat
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical Packing
open Phys.Bands Wedge.Spin.Fold Phys.Reader Branched Branched.Reduce
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m k l o d t : ℕ}
  {κ κ' : Replace.Packet F} {lit : Mem Bool} {γ : Fin n → Bool}
  {x : Postorder.Job F} {δ : Postorder.Split.Table}
  {ys xs : List (Slip F (Fin n))} {a b c : Slip F (Fin n)}
  {v w : Stamp n} {L : Set (Fin n)} {i j : Fin n}

variable {S : Set (Stamp n)} {z : Fin n → F}
  {a₀ : Slip F (Fin n)} {d₀ : ℤ}


def applyRows (S : Set (Stamp n)) (z : Fin n → F) :
    List (Slip F (Fin n)) → (Fin n → F)
  | [] => z
  | a :: xs => if Bands.stamp a ∈ S then rebase a.center a.values (applyRows S z xs)
    else applyRows S z xs

theorem apply_join (p : Upright a) (g : Joins a b) :
    applyRows S z (a::b::xs) = applyRows S z (Fold.joined a b::xs) := by
  have t : a.values b.center = 1 := g.1 ▸ p.2
  simp only [applyRows,Bands.stamp,Fold.joined,g.1,g.2]
  by_cases e : (b.domain,b.center) ∈ S
  · simp only [e,ite_true];exact Fold.same_map t _
  simp only [e,ite_false]

theorem apply_fold (t : Sound xs) : applyRows S z (Fold.fold xs) = applyRows S z xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have p := t a (List.mem_cons_self ..)
    have q := ih (sound_tail t)
    rw [Fold.fold]
    cases s : Fold.fold xs with
    | nil =>
      rw [s] at q
      simp only [Fold.insert,applyRows,← q]
    | cons b ys =>
      rw [s] at q
      rw [Fold.insert]
      have e : applyRows S z (a::b::ys) = applyRows S z (a::xs) := by
        simp only [applyRows] at q ⊢
        rw [q]
      split
      next g => rwa [← apply_join p g]
      exact e

theorem apply_broad (p : ∀ x ∈ S, ¬Tiny x.1) :
    applyRows S z (broad xs) = applyRows S z xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [broad,List.filter_cons]
    unfold broad at ih
    split
    · rw [applyRows,applyRows,ih]
    next b =>
      have v : Tiny a.domain := by simpa [Fold.tiny] using b
      rw [ih,applyRows,ite_eq_right (fun r => p (Bands.stamp a) r v)]

end NR15.Coat
