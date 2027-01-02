import NR15.Height.Inverse

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}

theorem nonnegative (e : Built b₀ α π p s P B) (h : Legal p s H)
    (f : physical (forestForm H B) = K) (a : Pick α X) (v : Feasible K X) :
    0 ≤ weight π X := by
  obtain ⟨y,g⟩ := (e.reads (weight π X) (weight s X) (raw B X)).mpr ⟨_,a,rfl,rfl,rfl⟩
  exact (((e.good.sound.bound g).1.contract h.zero_slack).scalar.1
    ((reading e f X).mpr v)).1

/-- Postorder overlap bound after an arbitrary local change of the
forest and the leaf bases. The second input is the representation just
after the principal pivot, prior to repricing. -/
theorem inverse_count {N M : Matrix I I F} {β : Structure I}
    {p₀ s₀ : I → ℤ} {Q : FamilyOut F I} {r₀ : Bool} {H₀ : Form F (I → F)}
    (e : Kept κ.Known b₀ m α π p s P B) (o : ∀ i, s i % 2 = 1)
    (x : Pick α X) (g : Chosen κ cut α X) (b : Blank α H)
    (h : Legal p s H) (f : physical (forestForm H B) = M)
    (d : Built r₀ β ρ p₀ s₀ Q E) (h₀ : Legal p₀ s₀ H₀)
    (f₀ : physical (forestForm H₀ E) = N)
    (a : Alt K) (l : Feasible K (X++Z)) (r : Principal (X++Z) K N)
    (y : ∀ Y, Pick α Y → ∃ W, Pick β W ∧ W.Perm Y)
    (q : Unique α K ρ X)
    (v : Equivalent α Z M N) (v₀ : Equivalent α [] M N)
    (z : Away α Z) (t : Even Z.length) :
    score (beginAt κ) cut α m none ≤ 5*(weight π X + weight p Z) + excess X + 8 := by
  refine physical_count e o x g b h f
    (inverse_witness e.clean.built x a l r q v ?_) z t
  intro Y k c
  have u : Feasible N Y := by simpa using (v₀ Y k).mp (by simpa using c)
  obtain ⟨W,j,perm⟩ := y Y k
  rw [← show weight ρ W = weight ρ Y from (perm.map ρ).sum_eq]
  refine nonnegative d h₀ f₀ j ⟨perm.nodup_iff.mpr u.1,?_⟩
  have a₁ := u.2
  rw [← f₀] at a₁ ⊢
  exact regular_reorder a₁ u.1 perm.symm


end NR15.Height
