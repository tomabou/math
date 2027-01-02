import NR15.Tier.WnMount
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

def input (n d : ℕ) [NeZero n] (z : Cabinet F) :=
  Refit.bare (logbook z) (Release.report n d z).2.1 (Release.report n d z).2.2

def output (n d H M : ℕ) [NeZero n] (z y : Cabinet F) (U : Grid F) :=
  Refit.alter n d H M (input n d z) y z U

set_option maxHeartbeats 1450000 in
theorem turn
    (s : Rail.Scale n d P₀ N H R b t₀ T) (a : Founded n d N H R b t₀ T z)
    (j : Prefixes.Pass n T z y)
    (v : Revived (Lobby.menu a₀ c τ.base τ.base σ) τ φ c.zone c.hidden d (2+6*T) y V K J M)
    (w : Lobby.Docket a₀ c τ.root φ τ.base σ d y V₀ labels symbols J
      ξ P E A ζ P₁ E₁ q P₂ E₂ O₁)
    (l : NR15.Root.Match.Lined (rowBits n d) (Slice.fullTable (logbook z) J) U) :
    Refit.Allowed n d N H R (Rail.finish b t₀ T) (input n d z) y z ∧
    NR15.Root.Match.Lined (rowBits n d) (Slice.fullTable (Release.report n d y).1
      (Spin.physical (forestForm O₁ E₂))) (output n d H R z y U) ∧
    Slice.Depth n (Release.report n d y).1
      (Weave.marked N H b (rowBits n d) (Release.report n d y).1) (t₀+(5*T+4)) := by
  obtain ⟨_,_,p,_⟩ := w.transcript
  have ap := v.approved
  rw [same_menu] at ap
  have levels := (rootbook v.table).valid
  have ch := charted_raw p v.source levels
  have z₁ := w.served.shaved.trace
  have held := after_trim a.chart (j.held a.chart ch a.valid) a.distinct a.wide z₁
  have x₀ := Refit.deep (T₁:=5*T+4) a.chart held (fun _ => Nat.sub_le ..) (by
    intro i
    apply (trace_le z₁ i).trans
    rw [← (ch.slots i).size]
    exact j.depth (a.valid i) (levels i)) a.count
  have d₁ := room s v.state le_rfl
  have q : 0 < N := by have := s.room;omega
  have sc : Refit.Scatter n d N H R (Rail.finish b t₀ T) y :=
    ⟨v.source,d₁,w.served.license,s.wide,s.rank,s.large,short_enough v.source z₁,
      fun m => w.served.permit v.source d₁ (Refit.stature q x₀) (s.height m)⟩
  have g := (Rail.longer j s.time).retains a.valid levels a.chart a.wide a.distinct a.rated p ap
    v.source w.served le_rfl s.positive
  have wide : (Release.report n d z).2.1.1 ≤ H*H := by
    rw [a.seen.actual a.wide]
    have := a.seen.bound s.cap
    have := s.rank
    omega
  obtain ⟨pay,grid⟩ := w.turn sc (a.seen.indexed a.wide) a.seen.rows wide s.small s.positive
    g v.task.color l
  exact ⟨pay,grid,w.source_shadow.depth x₀⟩

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
