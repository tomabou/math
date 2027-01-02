import NR15.Tier.WoMount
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

def backdrop (n d : ℕ) (z₀ : Shelf F) (v : Grid F) : Shelf F :=
  (((rawBoard n d v,z₀.fee),z₀.old),z₀.owner,z₀.cut)

def canvas (J : Matrix (Fin n) (Fin n) F) : Grid F :=
  fun i j => J (Fin.ofNat n i) (Fin.ofNat n j)

theorem encoded (v : Alt J) (g : Graded J (rowBits n d) Bool.not) :
    Flip.Encodes (rawBoard n d (canvas J)) J (rowBits n d) := by
  refine ⟨rfl,fun i => congrFun (Retie.lit_bits n d) i,?_,v,g⟩
  intro i j _
  change J (Fin.ofNat n i.val) (Fin.ofNat n j.val) = J i j
  simp

def Closed (task : Reprice.Task (Ordinary.Name p₁ S₀) n) (s : S ⊆ S₀)
    (d N H R b t T : ℕ) (z₀ : Shelf F) (c : Upper (Fin n)) (f : Fin n → Fin n)
    (π : Fin n → ℤ) (J : Matrix (Fin n) (Fin n) F) (z y : Cabinet F) (U : Grid F) : Prop :=
  ∃ ξ P E A ζ P₁ E₁ q P₂ E₂ O₁, topForm A E = J ∧
    Rail.Recovered task s d N H b (t+(5*T+4)) (backdrop n d z₀ (canvas J)) c f π E A y
      (output n d H R z y U) ξ P E A ζ P₁ E₁ q P₂ E₂ O₁

set_option maxHeartbeats 1550000 in
theorem close
    (e : Rail.Grant task s d N H R b t₀ T z₀ V₀ W₀ D' p₀ u₁ h₁ a c f root π q Q A₀ O)
    (a₁ : Founded n d N H R b t₀ T z) (j : Prefixes.Pass n T z y)
    (w : τ.root = completed f task)
    (v : Revived (Lobby.menu ((Branched.layout task).restrict s) c τ.base τ.base (signs (rowBits n d)))
      τ (localPeer ((Branched.layout task).restrict s) c) c.zone c.hidden d (2+6*T) y V K J M)
    (h : Alt J) (g : Graded J (rowBits n d) Bool.not)
    (l : NR15.Root.Match.Lined (rowBits n d) (Slice.fullTable (logbook z) J) U) :
    Refit.Allowed n d N H R (Rail.finish b t₀ T) (input n d z) y z ∧
    Closed task s d N H R b t₀ T z₀ c f τ.base J z y U := by
  have lab : ∀ i : Fin n, z₀.owner i.val = (effective c.zone τ.root i).val := by
    rw [w,e.named]
    exact e.ok.names
  obtain ⟨ξ,P,E,A,ζ,P₁,E₁,q',P₂,E₂,O₁,m⟩ := dispatch (labels:=z₀.owner) (symbols:=z₀.cut)
    v (encoded h g) lab e.ok.virtual
  obtain ⟨pay,grid,cnt⟩ := Pinnacle.turn e.scale a₁ j v m l
  obtain ⟨bound,wide⟩ := m.scale e.scale.cap v.source
  have new := m.upper
  rw [w,e.named] at new
  have book := m.stored (spacious e.stored.strong e.ok.leaves) v.task.partners v.source
  have sort := m.sorted v.source
  have ph : topForm A E = J := m.physical
  rw [w] at m
  subst J
  exact ⟨pay,ξ,P,E,A,ζ,P₁,E₁,q',P₂,E₂,O₁,rfl,m,e.named,new,book,sort,grid,cnt,bound,wide,v.source⟩

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
