import NR15.Tier.NcAction
import NR15.Tier.JfMaterial
import NR15.Tier.MePaid
import NR15.Regrade.Files
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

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
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR53.Branched.Rescan.Period
open NR53.Phys.Bands NR53.Phys.Reader.Collect
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
variable {d₀ : ℕ} {a₀ : Fin n → Fin n} {Z : Mem Bool} {b₁ : Bank.New F n}

open NR15.Radius NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
local notation "S₀" => batch n d p H v old newer z x

open NR15.Filtered NR15.Reel NR15.Log NR53.Branched.Refill
open Matrix
variable {κ κ' : Replace.Packet F} {μ : Fin n → Prop}


theorem earlier_orderly (e : Bar.File τ z x d)
    (b : Holds A w L J S (Branched.layout τ) d v l x) :
    Orderly n (prior n z x).2 ∧ Transit.Sane n (prior n z x).2 := by
  obtain ⟨_,_,g,p⟩ := e.forest
  obtain ⟨_,i⟩ := detach e.width e.proper g e.separate e.leaf e.side p
  obtain ⟨_,m⟩ := (Middle.strip i b e.twin).2.1
  obtain ⟨_,_,_,k,_⟩ := m.saved
  exact ⟨orderly k.taped m.size,Transit.sane k.taped m.size⟩

theorem color_block (e : Bar.File τ z x d)
    (p : BasisMove (Branched.layout τ) G) : Transmit.Block d G := by
  have h := e.twin
  change Branched.Twin (Branched.layout τ) (Branched.signs (readColors n x)) at h
  rw [e.side,row_bits,e.rows] at h
  apply Transmit.separated
  intro i j b
  rcases p.group i j b with rfl|⟨k,g,f,rfl,rfl⟩
  · rfl
  have v : Branched.signs (rowBits n d) ((Branched.layout τ).leg (k,g)) =
      Branched.signs (rowBits n d) ((Branched.layout τ).leg (k,f)) := by
    cases g <;> cases f
    · rfl
    · exact h k
    · exact (h k).symm
    rfl
  simp only [Branched.signs,Branched.rowBits,decide_eq_true_eq] at v
  split at v <;> split at v <;> omega

end NR15.Shoal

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


include v₀ in
theorem Trip.prior_basis : Old.basis n (prior n (Shoal.floor d y) x).2
    (prior n (Shoal.floor d y) x).2.1 = B := by
  obtain ⟨_,_,e⟩ := v₀.job.ready
  have a := v₀.floor.lower.showAt
  have j := v₀.floor.lower.desk
  have b := before_change a.width a.proper j.roots j.separate j.leaf j.side j.physical e.holds e.twin
  obtain ⟨v₁,_⟩ := prior_clean a v₀.books j (a.equate e.rows) (Shoal.route v₀.map v₀.job.plain)
  rwa [v₁,Gauge.relabel_one] at b

end NR15.Regrade
