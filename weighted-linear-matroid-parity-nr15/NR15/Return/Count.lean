import NR15.Return.Sieve
import NR53.MarkBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Branched.Restitch NR53.Skew
open NR53.Postorder NR53.Postorder.Split NR53.Wedge.Spin.Crop
variable {f g : Refill.File F} {a : Fin m ↪ Fin n} {i j₀ : Fin m}
  {c : Upper (Fin n)} {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {G K : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ : Replace.Packet F}
  {Z : Set (Fin n)} {z : Shelf F}

theorem joined_count {l : ℕ} (Y : Fin l → Set (Fin n)) (δ : Fin l → Bool)
    (f : ∀ i j, i ≤ j → Y i ⊆ Y j ∨ ∀ k ∈ Y i, k ∉ Y j)
    (d : ∀ i j, Y i = Y j → δ i = δ j → i = j) :
    l ≤ 2*(2*n+1) := by
  let u := fun i => (Y i).toFinset
  let R := univ.image u
  have g (i j) (a : i ≤ j) (k : Fin n) (x : k ∈ u i) (y : k ∈ u j) : u i ⊆ u j := by
    simp only [u,Set.mem_toFinset] at x y
    rcases f i j a with h|h
    · simpa [u] using h
    · exact (h _ x y).elim
  have h : Contacts.Laminar R := by
    intro A e B w k x y
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    obtain ⟨j,_,rfl⟩ := mem_image.mp w
    exact (le_total i j).imp (fun a => g i j a k x y) (fun a => g j i a k y x)
  have c : R.card ≤ 2*n+1 := by
    simpa using h.count (M:=univ) (fun X _ => subset_univ X)
  let r : Fin l → Bool × ↥R :=
    fun i => (δ i,⟨u i,mem_image_of_mem _ (mem_univ _)⟩)
  have a : Function.Injective r := by
    intro i j v
    have e : u i = u j := congrArg (fun q => q.2.val) v
    exact d i j (by simpa [u] using e) (congrArg Prod.fst v)
  have b := Fintype.card_le_of_injective r a
  simpa using b.trans (show Fintype.card (Bool × ↥R) ≤ 2*(2*n+1) by
    simpa using Nat.mul_le_mul_left 2 c)

variable {S₀ : Selection t.rows} {u : Data F}
variable [NeZero n] {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
namespace Base
variable (v : Base t X S₀ u n e c r ρ π τ s Q A₀ K)
include v

open NR53.Repair.Actual

theorem concise : u.1.2.2.1.old.1 ≤ 2*(2*n+1) := by
  let μ := u.1.2.2.1.old
  have h := v.shelf.tape.taped.span
  rw [zero_add,← v.shelf.length] at h
  exact joined_count (fun i : Fin μ.1 => Old.area n μ i.val)
    (fun i => s (Old.pin n μ i.val))
    (fun i j l => h.nested i.val j.val (Nat.zero_le _) l j.isLt)
    (fun i j a b => Fin.ext (v.stored.short _ i.isLt _ j.isLt a b))

end Base

end NR15.Port
