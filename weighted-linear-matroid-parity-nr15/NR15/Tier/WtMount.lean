import NR15.Tier.WsMount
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
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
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

def orient {I : Type} (e : Reprice.Task I n) (root : Fin n → Fin n) : Reprice.Task I n where
  place := (Equiv.prodCongrRight (fun k => if root (e.snd k) = e.fst k
    then (⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ : Bool ≃ Bool) else Equiv.refl Bool)).trans e.place
  toll := e.toll
  even := e.even
  viable := e.viable

theorem orient_label {I : Type} (e : Reprice.Task I n) (root : Fin n → Fin n) (k : I) (b : Bool) :
    Recording.label (orient e root) (e.place (k,b)) =
      if root (e.snd k) = e.fst k then e.fst k else e.snd k := by
  simp [Recording.label,orient,Reprice.Task.name,Reprice.Task.snd]
  by_cases h : root (e.place (k,true)) = e.fst k <;> simp [h] <;> rfl

theorem root_labels
    (e : Nested.Space ((Branched.layout task).restrict s) c)
    (g : Under m τ (localPeer ((Branched.layout task).restrict s) c) c.zone c.hidden χ)
    (x : i ∈ c.zone) (u : i ∉ c.hidden) :
    τ.root i = Recording.label (orient task τ.root) i := by
  obtain ⟨⟨j,b⟩,rfl⟩ := (Set.ext_iff.mp e.cover i).mp x
  let a := (Branched.layout task).restrict s
  let k : Ordinary.Name p₁ S₀ := .inl j
  have h : part τ.root (τ.root (a.leg (j,b))) = {a.leg (j,b),a.leg (j,!b)} := by
    have w := (g.fiber x u).1
    rw [localPeer,ite_eq_right u,Layout.peer_leg] at w
    exact w
  change τ.root (task.place (k,b)) = _
  change _ = Recording.label (orient task τ.root) (task.place (k,b))
  rw [orient_label]
  have s₁ : τ.root (task.snd k) = τ.root (task.place (k,b)) := by
    change task.snd k ∈ part τ.root (τ.root (a.leg (j,b)))
    rw [h]
    cases b
    · exact Or.inr rfl
    exact Or.inl rfl
  have s₂ : τ.root (task.snd k) = task.fst k ∨ τ.root (task.snd k) = task.snd k := by
    have j₀ : τ.root (task.snd k) ∈ part τ.root (τ.root (a.leg (j,b))) :=
      (τ.fixed _).trans s₁
    rw [h] at j₀
    cases b
    · exact j₀
    exact Or.symm j₀
  rw [← s₁]
  split
  · assumption
  exact s₂.resolve_left (by assumption)

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
