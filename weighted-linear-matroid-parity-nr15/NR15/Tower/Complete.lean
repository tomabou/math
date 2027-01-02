import NR15.Tower.Walk
import NR53.TieLabMidImport
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tower

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR15.Ridge NR15.Crown
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x : Fin n} {a b : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {κ : Archive F (Fin n)} {f : ℕ → ℕ}


variable {z₀ : Cabinet F} {K : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}


def Whole (κ : Archive F (Fin n)) (c : Deck F n) (π : Fin n → ℤ) :=
  ∀ i, ∃ f, Route κ c π i 0 κ.count f

abbrev stored (n : ℕ) (z : Cabinet F) :=
  Branched.orderTag n (Collect.extract (Roll.layer z))

open NR53.Repair.Actual.Middle
theorem complete (l₀ : (Repair.printed z₀).1.1 = n) (b : Proper n z₀)
    (r₀ : Roots a (currentPin n z₀) (Repair.shade n z₀)
      (evalAt n z₀.1.1.1.2) (piles n z₀) K M) (v : Sums (deck n z₀)) :
    Whole (stored n z₀) (deck n z₀) (leafPrice n z₀) := by
  obtain ⟨T,w⟩ := r₀.shelfFamily
  let g := currentPin n z₀
  let S := {i : Fin n | g i = i}
  have q := shown l₀ b
  have h : Covers (Roll.layer z₀) g (evalAt n z₀.1.1.1.2) (piles n z₀) S :=
    ⟨q.size,fun i _ => q.head i,fun i _ => q.price i,fun i _ => q.saved i,
      fun i e => (e (r₀.fixed i)).elim⟩
  have k (j) (_ : j ∈ S) : Past (piles n z₀) (leafPrice n z₀)
      (evalAt n z₀.1.1.1.2) j (part g j) := by
    intro i t
    rw [leafPrice,startPrices,show currentPin n z₀ i = j from t]
    exact ⟨r₀.valid _,rfl⟩
  have y := tracks (b₀:=start (Roll.layer z₀)) (T:=T) h w k
    (fun i _ => v i) (Nat.lt_succ_self _)
  exact fun i => (y.2 _ (Prefix.refl _)).line i (r₀.fixed i)


end NR15.Tower
