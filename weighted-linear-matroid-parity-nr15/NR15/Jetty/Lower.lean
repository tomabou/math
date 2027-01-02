import NR15.Jetty.Stable
import NR15.Jetty.Union
import NR15.Jetty.Below
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Regrade



open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR15.Shoal
variable {T cap e f : ℕ} {b₁ b₀ : Bank.New F n}
  {book : Mem Chain.Strip} {Z₀ Z₁ : Chain.Desk F} {δ μ : ℝ}
set_option quotPrecheck false

variable (v₀ : Trip τ A c L l v d old newer labels z x K M P R W H m solver y u book k t B ν G D)
local notation "X₀" => source τ z x old newer P R
local notation "s₀" => batch n d p H v old newer (Shoal.floor d y) x
local notation "out₀" => ((s₀).changes solver)
local notation "g₀" => destination ν s₀ out₀
local notation "init₀" => Descent.initial X₀ K
local notation "low₀" => bottom solver u D (Shoal.floor d y) x s₀ labels

local notation "file₀" => prior n (Shoal.floor d y) x
local notation "mask₀" => hits (Branched.layout τ) old newer
local notation "z₀" => Shoal.floor d y


open NR15.Jetty
include v₀
set_option maxHeartbeats 1800000

variable {f : Replace.Packet F}

theorem Trip.revived (r : Pine.FullRecord n f (currentPin n z) (piles n z))
    (s : Pine.Separate n f mask₀) :
    Pine.Preserves (file₀).2 f mask₀ := by
  have g : Pine.Below f (X₀).hit u := Pine.Below.route v₀.map (Pine.FullRecord.below r)
  obtain ⟨_,_,h⟩ := v₀.job.ready
  have a := v₀.floor.lower.showAt
  have b := v₀.floor.lower.desk
  obtain ⟨_,q⟩ := detach a.width a.proper b.roots b.separate b.leaf b.side b.physical
  have k := Middle.strip q h.holds h.twin
  obtain ⟨_,p⟩ := k.2.1
  obtain ⟨_,_,_,j,_⟩ := p.saved
  have c := Cedar.legal j p.size
  have u₀ : Canopy.Sorted n (slips z₀) := Canopy.collected (z:=Roll.layer z₀) a.width
  have v := u₀.trim k.2.2.2.1
  have d := (Pine.fromSorted (Z:=Set.univ) (c.valid v)).1
  have w₀ : Thick (Meter.system u) := Shoal.route v₀.map v₀.job.plain
  have l : Thick (Ridge.deck n z₀) := by unfold Ridge.deck;rw [a.owner,a.pile];exact w₀
  obtain ⟨ys,v₁,m₁⟩ := Shoal.plain a v₀.books b (a.equate h.rows) l
  have r₀ := v₀.slip
  rw [a.owner,a.pile] at r₀
  exact Pine.survived r₀ g.read s v₁ m₁ x d (g.kept r₀)


end NR15.Regrade
