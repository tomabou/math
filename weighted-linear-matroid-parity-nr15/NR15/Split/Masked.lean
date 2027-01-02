import NR15.Split.Tag

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {N H a b M : ℕ} {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n}
  {ρ : Fin n → Fin n} {π : Fin n → ℤ}


open NR15.Root.Solo NR53.Branched.Rescan.Period NR15.Flag.Macro NR15.Flag.Macro.Migrate
variable {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}


open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {E clocks : Mem ℕ} {deck : Deck F}

variable {φ : Fin n ≃ Fin n} {m₀ : Maps} {K : Selection p}
  {deck' : Deck F}

theorem moreBits.eq (v : ∀ j, i ≤ j → deck j = deck' j) (d a : ℕ) :
    moreBits deck d i a = moreBits deck' d i a := by
  induction d generalizing i a with
  | zero => rfl
  | succ d ih =>
    simp only [moreBits,v i le_rfl]
    split
    · exact ih (fun j l => v j (by omega)) _
    rfl

theorem moreBits.spin_eq (y : Mapped φ m₀) (d : ℕ) (a : Fin n) :
    moreBits (spin n i deck m₀) d i a.val = moreBits deck d i (φ a).val := by
  cases d with
  | zero => rfl
  | succ d =>
    simp only [moreBits,spin,store_same,Cargo.compose,tab_in _ _ a.isLt,y.direct]
    split
    · exact moreBits.eq (fun j l => store_other _ _ (by omega)) _ _
    rfl

theorem shift_leg (φ : Fin n ≃ Fin n) (task : Reprice.Task (Ordinary.Name p S₀) n)
    (l : Fin p × Bool) :
    (Branched.layout (shift φ task)).leg l = φ.symm ((Branched.layout task).leg l) := by
  rcases l with ⟨l,_|_⟩ <;> rfl

def AgreeOn (task : Reprice.Task (Ordinary.Name p S₀) n)
    (J K : Selection p) (L : Set (Fin n)) :=
  ∀ l : Fin p, (Branched.layout task).leg (l,false) ∈ L → (l ∈ J ↔ l ∈ K)

theorem Masked.advance (q : Masked h i task J g deck)
    (y : Mapped φ m₀)
    (u : ∀ a, a ∈ f.shape.hidden ↔ φ a ∈ g.shape.hidden)
    (v : AgreeOn task J K g.shape.hidden) :
    Masked h i (shift φ task) K f (spin n i deck m₀) := by
  intro l a
  rw [u,shift_leg,φ.apply_symm_apply] at a
  rw [moreBits.spin_eq y,shift_leg,φ.apply_symm_apply]
  exact (q l a).trans (v l a)

theorem Masked.keep (q : Masked h i task J g deck)
    (u : f.shape.hidden = g.shape.hidden)
    (v : AgreeOn task J K g.shape.hidden) : Masked h i task K f deck := by
  intro l a
  rw [u] at a
  exact (q l a).trans (v l a)

theorem SeenAt.shifted (q : SeenAt task J g)
    (u : ∀ a, a ∈ f.shape.hidden ↔ φ a ∈ g.shape.hidden)
    (v : ∀ a, f.bits a = g.bits (φ a)) :
    SeenAt (shift φ task) J f := by
  intro l t
  rw [u,shift_leg,φ.apply_symm_apply] at t
  rw [v,shift_leg,φ.apply_symm_apply]
  exact q l t


end NR15.Stairs
