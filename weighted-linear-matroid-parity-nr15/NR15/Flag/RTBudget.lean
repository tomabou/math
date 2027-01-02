import NR15.Flag.RTReaches

/-! All levels at once give a uniform bound on the number of exceptional records. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Skew NR15.Height NR15.Tier.Track Module
open Finset
open scoped Classical
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Wedge.Ext F (I → F)
variable {θ η : Option ℤ} {a b l w u d : ℤ}
  {p q s π ρ : I → ℤ} {X Y Z : List I}
variable [DecidableEq I] [Fintype I]
variable {x y z : Wedge.Ext F (I → F)} {A : Form F (I → F)} {L : Set I}
  {α β : Spin.Structure I} {H : Form F (I → F)}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {P : FamilyOut F I} {r : Bool}

variable {S : Finset ℤ} {i j k : I} {v : I → F} {h : v j = 1}

def levels (κ : Archive F I) (i : I) (k : ℕ) :=
  Icc (age κ i k + beginAt κ k) (age κ i k + beginAt κ k + 2*lengthAt κ k)

def path (κ : Archive F I) (X : List I) (m n : ℕ) :=
  (Ico m n).filter (fun k => ∀ t ∈ X, κ.zone k t)

def overlap (A : Finset ℕ) (L : ℕ → Finset ℤ) (v : ℤ) :=
  A.filter (fun k => v ∈ L k)

/-- The bound on excess applies to each collection of levels.
Take all levels containing at least five intervals to see that
the sum of the excesses is bounded. -/
def Bounded (A : Finset ℕ) (L : ℕ → Finset ℤ) (W : ℤ) :=
  ∀ S : Finset ℤ, ∑ v ∈ S, ((overlap A L v).card:ℤ) ≤ W + 4*S.card

theorem earn_sum (κ : Archive F I) (S : Finset ℤ) (i : I) (X : List I) (m n : ℕ) :
    earnAt κ S i X m n = ∑ v ∈ S, ((overlap (path κ X m n) (levels κ i) v).card:ℤ) := by
  have q (k : ℕ) (t : ℤ) :
      Height.meet (some (t-age κ i k)) (beginAt κ k) (lengthAt κ k) =
      if t ∈ levels κ i k then 1 else 0 := by
    simp only [Height.meet,levels,mem_Icc]
    omega
  unfold earnAt award
  rw [←sum_filter]
  simp only [marks,q]
  rw [sum_comm]
  simp only [overlap,path,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem chain (h : Kept κ.Known r m α π p s P B) (o : ∀ i, s i % 2 = 1)
    (u : Pick α X) (g : i ∈ X) (e : Reaches p w (raw B X)) :
    Bounded (path κ X m (m+α.nodes)) (levels κ i) (5*(weight π X - w) + 4) := by
  intro S
  have x := (carry h o u g S).single
  rw [←earn_sum]
  by_contra! a
  exact e (suppressed x (by omega))

section
variable {U V₀ : Finset ℕ} {f : ℕ → Finset ℤ}

theorem Bounded.subset (e : Bounded U f d) (i : V₀ ⊆ U) :
    Bounded V₀ f d := by
  intro S
  refine le_trans (sum_le_sum fun j _ => ?_) (e S)
  exact Int.ofNat_le.mpr (card_le_card (filter_subset_filter _ i))

theorem Bounded.grow (e : Bounded U f d) (i : d ≤ a) : Bounded U f a :=
  fun S => (e S).trans (add_le_add_left i _)

theorem Bounded.nonneg (e : Bounded U f d) : 0 ≤ d := by
  simpa using e ∅

theorem remove_excess (U : Finset ℕ) :
    ∃ R ⊆ U, R.card = U.card - 4 ∧ (U \ R).card ≤ 4 := by
  obtain ⟨R,d,b⟩ := exists_subset_card_eq (s:=U) (Nat.sub_le U.card 4)
  exact ⟨R,d,b,by rw [card_sdiff_of_subset d,b];omega⟩
end

end NR15.Flag.RT
