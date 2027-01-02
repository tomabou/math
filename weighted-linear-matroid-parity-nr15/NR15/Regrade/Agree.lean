import NR15.Regrade.Index
import NR15.Reed.Fold
import NR15.Reed.Ride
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

variable {κ : Replace.Packet F}

include v₀
set_option maxHeartbeats 1200000 in
theorem Trip.agree (p₀ : Pine.FullRecord n κ (currentPin n z) (piles n z))
    (sep₀ : Pine.Separate n κ mask₀) (a₀ : Reel.Orderly n κ) :
    Reel.uncharged κ mask₀ κ.1 = Reel.uncharged (file₀).2 mask₀ (file₀).2.1 := by
  obtain ⟨_,_,h⟩ := v₀.job.ready
  have a := v₀.floor.lower.showAt
  have b := v₀.floor.lower.desk
  obtain ⟨_,q⟩ := detach a.width a.proper b.roots b.separate b.leaf b.side b.physical
  have k := Middle.strip q h.holds h.twin
  obtain ⟨_,p⟩ := k.2.1
  obtain ⟨_,_,_,j,_⟩ := p.saved
  obtain ⟨_,_,_,j₀,_⟩ := q.saved
  have c := Cedar.legal j p.size
  have u₀ : Canopy.Sorted n (slips z₀) := Canopy.collected (z:=Roll.layer z₀) a.width
  have g := u₀.trim k.2.2.2.1
  have m₀ : Reed.Intact n κ mask₀ (currentPin n z₀) (piles n z₀) := by
    rw [a.owner,a.pile]
    exact Reed.Intact.route v₀.map (Reed.init p₀) (fun _ e => e)
  have w₀ : Thick (Meter.system u) := Shoal.route v₀.map v₀.job.plain
  have l : Thick (Ridge.deck n z₀) := by unfold Ridge.deck;rw [a.owner,a.pile];exact w₀
  obtain ⟨ys,v₁,m₁⟩ := Shoal.plain a v₀.books b (a.equate h.rows) l
  have s := v₀.slip
  have o := Reel.orderly j₀.taped q.size
  have e := Reed.equal a₀ o p₀.1 s.1 (m₀.preserves s) (fun _ d _ => Pine.paired s m₀.archive d)
  have t := (Pine.fromSorted (Z:=Set.univ) (c.valid g)).1
  exact e.trans (Reed.removal x o (Reel.orderly j.taped p.size) s.1 t m₁ v₁
    (Pine.separated s m₀.archive sep₀))


end NR15.Regrade
