import NR15.Tier.QqRefine
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}

open Rescan.Period Rescan.Period.Partition Finset Phys Wedge Wedge.Recover
open scoped Classical
variable {L D : Set (Fin n)} {part : Rescan.Period.Partition n}

open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
variable [DecidableEq F] {h : Kit n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
variable {l : ℤ} {root : Fin n → Fin n} {hv : v a = 1}

variable {α β : Upper (Fin n)} {ρ : Fin n → Fin n} {r : Bool}
  {base : Rescan.Period.Partition n}

open NR15.Tier.Track
variable {m : ℕ} {a₀ b₀ : Structure (Fin n)}

structure Active (h : Kit n u) (m t : ℕ) (a₀ : Structure (Fin n))
    (f σ : Fin n → ℤ) (P : FamilyOut F (Fin n))
    (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)) : Prop where
  lower : m ≤ t
  upperBound : t ≤ u.1.2.1
  span : (orderTag n u.1.2).Span m t a₀.zone
  kept : ∃ S, NR15.Tier.Track.Sub S P ∧ River h t a₀ f σ S A₀ ∧
    Rated (orderTag n u.1.2) (payline u 0) m t a₀.zone f A₀ S

namespace Active

theorem layout (a : Active h m t a₀ f σ P A₀) : ∃ part : Rescan.Period.Partition n, Layout u t part := by
  obtain ⟨_,_,q,_⟩ := a.kept
  exact q.packed.layout

theorem void (h : Kit n u) (a : Layout u t part) (e : t ≤ u.1.2.1) :
    Active h t t .void f σ (neutral F (Fin n)) (LinearEquiv.refl _ _) :=
  ⟨le_rfl,e,Archive.Span.empty,_,.self ⟨rfl,rfl,rfl,rfl⟩,River.void a h,voidRated ..⟩

theorem terminal (q : River h t a₀ f σ (leaf F f σ a a₀.zone) (LinearEquiv.refl _ _))
    (e : t ≤ u.1.2.1) :
    Active h t t a₀ f σ (leaf F f σ a a₀.zone) (LinearEquiv.refl _ _) :=
  ⟨le_rfl,e,Archive.Span.empty,_,.self (.inl ⟨rfl,rfl,rfl,rfl⟩),q,leafRated ..⟩

theorem adjust {σ' : Fin n → ℤ} (u₀ : Active h m t a₀ f σ P A₀)
    (v : ValidAt a₀.zone P f σ)
    (e : ∀ i ∈ a₀.zone, f i = π i ∧ σ i = σ' i) :
    Active h m t a₀ π σ' P A₀ := by
  obtain ⟨S,b,q,s⟩ := u₀.kept
  exact ⟨u₀.lower,u₀.upperBound,u₀.span,S,b,q.adjust e,
    s.retune (fun _ _ _ _ g => v.stays (Submodule.subset_span ⟨_,_,_,b.sub g⟩))
      (fun i d => (e i d).1)⟩

theorem merge (u₀ : Active h m t a₀ f σ P A₀)
    (u₁ : Active h t p b₀ f σ R A₁)
    (d : Disjoint a₀.zone b₀.zone)
    (v : Confined A₀ a₀.zone) (g : Confined A₁ b₀.zone)
    (split : ∀ ⦃Δ w b x y w' b' x' y'⦄, P w b x y → R w' b' x' y' →
      Chose Δ (a₀.zone ∪ b₀.zone) (A₀.trans A₁) (x*x') →
      Chose Δ a₀.zone A₀ x ∧ Chose Δ b₀.zone A₁ x') :
    Active h m p (.merge a₀ b₀) f σ (combine P R) (A₀.trans A₁) := by
  obtain ⟨S,k,q,s⟩ := u₀.kept
  obtain ⟨T,y,t₀,r⟩ := u₁.kept
  have e := Away.of_span u₁.lower u₁.span d.symm
  refine ⟨u₀.lower.trans u₁.lower,u₁.upperBound,u₀.span.join u₁.span d,_,k.both y,
    q.merge t₀ e d v g,Rated.fork d u₀.span u₁.span u₀.lower u₁.lower u₁.upperBound ?_ s r⟩
  exact fun _ _ _ _ _ _ _ _ _ a b => split (k.sub a) (y.sub b)

end Active
end NR53.Recovery.Mid.Fir.Fast
