import NR15.Tier.WxMount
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

namespace JoinedAt
variable (s₁ : JoinedAt n d b W solver w c τ φ z μ X C M G D a₀ α β P A₀ E B p q O M')
include s₁

theorem gauge : BasisMove a₀ G := s₁.service.joined.motion.gauge

theorem localG : Block X G := by
  rw [← s₁.extracted.zone]
  exact s₁.service.joined.motion.localGauge

theorem graded (u : Graded J (rowBits n d) Bool.not) :
    Graded (transport G J) (rowBits n d) Bool.not := by
  rw [← s₁.width] at *
  exact NR53.Repair.Actual.Forest.graded s₁.intro.supply.ready.twin s₁.gauge u

variable (names : ∀ i, labels i.val = (restricted X τ.root i).val)
include names

set_option maxHeartbeats 1200000 in
theorem restoration (h : Rect z' V (transport D C))
    (e : z' = replant solver w n z μ labels R U) :
    Restored (invoice z τ c.hidden (transport G (Uncut.change C M)))
      (currentPin n z) (evalAt n z.1.1.1.2) (piles n z) C D (z',V) := by
  have w₀ := s₁.posting
  have a := s₁.extracted
  have r₀ := s₁.intro
  have u := s₁.service
  have d := s₁.positioned
  have m := s₁.marked
  obtain ⟨pin,Y,s⟩ := w₀.panels_fast a r₀ u names
  have p : Patched n X z (ledger n w.file.rows labels (jobOut solver w)) q pin z' :=
    e.symm ▸ s.patched m w₀.typed R U
  have b := p.roots s w₀.region w₀.roots d.nested d.scope d.unchanged d.inside d.outside
    w₀.colors h.1 (p.shade_eq ▸ h.2.1) d.inject
  have g : ∀ i ∈ X, labels i.val = (τ.root i).val := by
    intro i h
    rw [names,restricted,ite_eq_left h]
  have y := w₀.receipt_fast a.zone u p s g
  have c := w₀.prices_fast a.zone u p s
  refine ⟨?_,?_,p.shade_eq,?_,d.link.shade,d.localD,d.link.unit,
    ⟨M',⟨h,p.proper,listed b (p.follows s w₀.region d.nested),?_,y⟩,d.chart⟩,?_,
      w₀.deadline_fast a.zone u p s⟩
  · change (Repair.printed z').1 = (n,(Repair.printed z).1.2)
    rw [p.size,w₀.bounds]
  · change (Repair.printed z).1.2 ≤ n
    rw [w₀.bounds];exact w₀.cap
  · change Carries _ (evalAt n z'.1.1.1.2) _
    rw [c];exact d.link.keep
  · obtain ⟨_,v⟩ := u.joined.kept
    have k := w₀.away
    have k : Scoped α.zone (currentPin n z) (ambient X (currentPin n z) (Uncut.change C M)) := by rw [a.zone]; exact k
    exact p.safe s w₀.region d.nested d.scope d.inside
      (u.chart r₀.supply k a.keyed).1.symm v.taped.built u.joined.motion.legal
  intro i k
  have l := w₀.protectedAt i k
  change Reserve _ (τ.base i) _ _ ((Repair.length (piles n z i) : ℤ) - Repair.length (piles n z i))
  rw [sub_self,← (w₀.exterior _ l).1]
  exact p.reserve l


theorem state (e : z' = replant solver w n z μ labels R U) (k : State n 0 z)
    (iss : Uncut.Issuer F) (h : HotSolves solver) (l : Even n) :
    State n 2 z' := by
  rw [e]
  exact s₁.posting.state s₁.extracted s₁.intro s₁.service s₁.marked names iss h l k R U

end JoinedAt

theorem MiddleLayer.names (u : MiddleLayer n d N H b W c τ φ z X C M buf) (i : Fin n) :
    Intake.tickets n (Intake.active n z buf) buf i.val = (restricted X τ.root i).val := by
  have v := u.order
  unfold Authorized at v
  dsimp only at v
  exact v.name i


theorem intact (v : Fallen n z T y δ) (i : Fin n) : TrueDepth (piles n y i) := by
  obtain ⟨r,h⟩ := v.lines
  rw [h.past]
  have t (k : ℕ) (a : k ≤ depthOf z i) : TrueDepth (Level.past z k i) := by
    induction k with
    | zero => exact v.valid i
    | succ k ih =>
      have b := ih (Nat.le_of_succ_le a)
      have s := Level.past_depth z i k
      have w : 0 < (Level.past z k i).2.1 := by
        rw [s]
        exact Nat.sub_pos_of_lt a
      unfold Level.past
      rw [Function.iterate_succ_apply']
      exact b.below.pop w
  exact t _ (v.bound i)

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
