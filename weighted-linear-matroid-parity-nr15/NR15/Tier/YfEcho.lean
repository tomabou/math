import NR15.Tier.QoRaised
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Track
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Skew
open Finset Module Matrix NR15.Height
open scoped Classical
variable {F I : Type} [Field F]
variable [DecidableEq I] [Fintype I]
  {x y z : Wedge.Ext F (I → F)} {a b l w o d e β : ℤ}
  {p q s π : I → ℤ} {θ η : Option ℤ}
  {X Y : List I} {i j k : I} {L J Δ : Set I} {A : Form F (I → F)} {v : I → F}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {P Q R S : FamilyOut F I}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {r : Bool}
variable {κ₁ : Archive F I} {ρ : I → I} {α : Upper I} {π₀ : I → ℤ}


def Echo (Δ L : Set I) (π p s : I → ℤ)
    (B : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)) : Prop :=
  (∃ i ∈ L, i ∈ Δ) → ∃ X : List I, ∃ b y, X.Nodup ∧ Exactly Δ L X ∧
    Exposure p s (weight π X) b (B (term F X.reverse)) y ∧ wipe y ≠ 0

def Echoing (Δ : Set I) (chk : Check F I) : Check F I :=
  fun t L π p s l j v B => chk t L π p s l j v B ∧ Echo Δ L π (stretch p j l) s B

theorem echo (u : Upper.Build r α ρ π p s P B)
    (val : trim P w b x y) (chosen : Chose Δ α.zone B x) :
    Echo Δ α.zone π p s B := by
  rintro ⟨i,hi,hΔ⟩
  obtain ⟨X,g,t,_,h⟩ := (u.reads w b x).mp ⟨y,val.1⟩
  have y₀ := u.good.sound.bound val.1
  have m := u.distinct g
  obtain ⟨Y,n,z,e⟩ := chosen
  have a := term_order (F:=F) m n (B.injective (h.symm.trans e))
  refine ⟨X,b,y,m,fun i => a.mem_iff.trans (z i),?_,?_⟩
  · rw [t,←h]
    exact y₀.1
  rcases val.2 with k|k
  · rw [k] at e
    have r : marks α.zone Δ = ∅ := card_eq_zero.mp (zero_count ⟨Y,n,z,e⟩ u.confined.one)
    have f : i ∈ marks α.zone Δ := mem_filter.mpr ⟨mem_univ _,hi,hΔ⟩
    simp [r] at f
  exact k

end NR15.Tier.Track
