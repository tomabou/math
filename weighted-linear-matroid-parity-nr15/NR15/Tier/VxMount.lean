import NR15.Tier.VwMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}

open Actual.Gauge Spin.Deferred.Nested
variable {ρ ψ : Fin n → Fin n} {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {m : Menu n}
  {J K G : Matrix (Fin n) (Fin n) F} {A : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR15.Filtered NR15.Cedar Branched.Rescan
variable {x : Tableau F}

open NR15.Small.Screen.Dual.Forecast.Sprint Wedge.Spin.Crop
variable {m₁ : ℕ} [NeZero m₁] {e₁ : Fin m₁ ↪ Fin n} {x₁ y₁ : Refill.File F}
  {L : Set (Fin n)} {c : ℕ}


def inside_tile (n : ℕ) (x : Refill.File F) (k b len : ℕ) :=
  ∀ o < x.count, Old.area n x.tape o ⊆ Old.area n x.tape k →
    ∃ j < len, o = b+j

namespace Tiled
variable (h : Tiled n x₁ x₁.count L) (g : Cedar.Legal n x₁.tape)
include h g

theorem contains (p : k < x₁.count) :
    ∃ m, ∃ (_ : NeZero m), ∃ (e : Fin m ↪ Fin n) (y : Refill.File F) (b j : ℕ),
      Vote.Extract x₁ y e b ∧ Normal m y ∧ j < y.count ∧ k = b+j ∧
        inside_tile n x₁ k b y.count := by
  obtain ⟨m,_,e,y,b,w,s,u,v,_,t⟩ := h.piece k p
  have eq := (Nat.add_sub_of_le v).symm
  have f : k-b < y.count := by omega
  refine ⟨m,inferInstance,e,y,b,k-b,w,s,f,eq,?_⟩
  intro l q z
  obtain ⟨i,x,_⟩ := g.named _ q
  have d : i ∈ Set.range e := w.inside _ f _ (by rw [Nat.add_sub_of_le v];exact z x)
  have r := t _ q _ d x
  obtain ⟨j,rfl⟩ := d
  have a : b ≤ l := le_of_not_gt (fun c => w.older _ c j x)
  exact ⟨l-b,by omega,(Nat.add_sub_of_le a).symm⟩

theorem wide : Wide n x₁.tape := by
  intro k u
  obtain ⟨m,_,e,y,b,j,w,s,f,rfl,_⟩ := h.contains g u
  exact wide_chunk w s f

theorem wins (u : k < x₁.count) : Wins x₁ n k := by
  obtain ⟨m,_,e,y,b,j,w,s,f,rfl,_⟩ := h.contains g u
  exact award w s f

theorem distinct : Cedar.Distinct n x₁.tape := by
  intro k u l d v t
  obtain ⟨m,_,e,y,b,j,w,s,f,rfl,z⟩ := h.contains g u
  obtain ⟨o,q,rfl⟩ := z l d v.symm.subset
  have r : Old.pin n x₁.tape (b+j) = Old.pin n x₁.tape (b+o) := by simp only [Old.pin,t]
  rw [w.pin f,w.pin q] at r
  rw [w.region _ f,w.region _ q] at v
  have p := s.concise _ f _ q (Set.image_injective.mpr e.injective v)
    (by rw [e.injective r])
  rw [p]

theorem earlier (u : k < x₁.count) : Pine.Earlier n x₁.tape (Old.area n x₁.tape k) x₁.count := by
  obtain ⟨m,_,e,y,b,j,w,s,f,_,z⟩ := h.contains g u
  intro t l o q a v d l₀ o₀
  obtain ⟨l,h,rfl⟩ := z _ (a.bound.trans_le q) l₀
  obtain ⟨o,r,rfl⟩ := z _ (v.bound.trans_le q) o₀
  exact segment_order w s (Nat.lt_of_add_lt_add_left d) r a v g

end Tiled

end Prefixes
end NR53.Repair.Actual.Middle.Veil
