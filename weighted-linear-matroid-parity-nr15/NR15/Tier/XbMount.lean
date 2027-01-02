import NR15.Tier.XaMount
import NR15.Flag.GlassBasis
import NR15.Flag.RailGrant
import NR15.Flag.RailRestore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}

def outside (c : Upper (Fin n)) := c.zone \ c.hidden

theorem ActiveCells.safe (h : ActiveCells n d N H b c y π p J U) :
    chosen (currentPin n y) π p ⊆ outside c := by
  rintro i ⟨j,g,h₀⟩
  have v : i ∈ cluster y j := h₀.symm
  exact ⟨h.scope j g v,Set.disjoint_left.mp (h.real j g) v⟩

theorem lift_gauge (g : BasisMove a₁ G) (w : Nested.Space a₀ c) (v : X ⊆ outside c)
    (m : Catalog X τ.root (localPeer a₀ c) a₁) :
    BasisMove a₀ G := by
  refine ⟨g.unit,?_⟩
  intro i j e
  rcases g.group i j e with rfl|⟨k,t,u,rfl,rfl⟩
  · exact .inl rfl
  by_cases h : t = u
  · rw [h]
    exact .inl rfl
  have ht : a₁.leg (k,t) ∈ X := m.zone.symm ▸ Set.mem_range_self _
  have hz := v ht
  obtain ⟨⟨l,b⟩,r⟩ := (Set.ext_iff.mp w.cover _).mp hz.1
  refine .inr ⟨l,b,!b,r.symm,?_⟩
  have e₁ := m.mate k t
  rw [localPeer,ite_eq_right hz.2,← r,Layout.peer_leg] at e₁
  rw [show u = !t by cases t <;> cases u <;> simp_all] 
  exact e₁.symm

theorem JoinedAt.outer
    (s₁ : JoinedAt n d b W solver w c τ (localPeer a₀ c) y μ X C M G D a₁ α β P E E₁ B p q O₁ M')
    (space : Nested.Space a₀ c) (v : X ⊆ outside c) :
    BasisMove a₀ G ∧ Block (outside c) G :=
  ⟨lift_gauge s₁.gauge space v s₁.posting.real,s₁.localG.widen v⟩

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
