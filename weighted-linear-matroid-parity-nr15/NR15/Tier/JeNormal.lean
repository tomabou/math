import NR15.Tier.UfBill
import NR15.Tier.JcPages
import NR15.Tier.JbRated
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


theorem repeated (g : BoardReady τ A w L J l s α q A₀) :
    Vote.Rated s.run.file n := by
  obtain ⟨Y,t⟩ := g.tape.kept
  exact Vote.repeatable (x:=s.run.file) g.tape.played (fun _ => rfl) t g.tape.size

theorem raised_normal (e : Bar.File τ z x d)
    (a : Holds A c L J S (Branched.layout τ) d v l x)
    (g : BoardReady τ A w L J l (S₀) α q A₀) :
    Normal n (S₀).run.file :=
  ⟨broad_tape (old:=old) (newer:=newer) (H:=H) e a,
    clipped (old:=old) (newer:=newer) (H:=H) e a,
    Canopy.Sorted.batch e.width (e.trace a) d p H v old newer,repeated g⟩

theorem increase (g : BoardReady τ A w L J l s α q A₀) (i : Fin n) :
    s.run.start n i ≤ s.run.old n i + 8 := by
  change (s.input.fill s.pairs).2.2 i.val ≤ s.input.fees i.val + 8
  rw [g.count]
  exact Raise.small_increase g.holds.names _

end NR15.Shoal
