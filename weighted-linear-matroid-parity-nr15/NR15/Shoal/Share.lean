import NR15.Shoal.Relay
import NR15.Bridge.Receipt
import NR15.Deposit.Bill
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

variable {b₁ : Bank.New F n} {Y : List (Fin n)}
open NR53.Skew NR53.Skew.Hubs

theorem cover (g : Y.Perm ((Branched.layout τ).order (chosen p old ∆ chosen p newer))) :
    Reach.Cover (source τ z x old newer P H) Y := by
  intro j a i t
  obtain ⟨k,h,b,rfl⟩ := (Branched.layout τ).real.mp a
  have e := congrArg τ.name t.symm
  change τ.name (Recording.label τ i) =
    τ.name (Recording.label τ (τ.place (.inl k,b))) at e
  simp only [Recording.label,Reprice.Task.right,Reprice.Task.snd,Reprice.Task.name,
    Equiv.symm_apply_apply] at e
  apply g.mem_iff.mpr
  apply (Branched.layout τ).real.mpr
  use k,h,i |> τ.place.symm |> Prod.snd
  change i = τ.place (Sum.inl k,(τ.place.symm i).2)
  rw [← e,Prod.mk.eta,Equiv.apply_symm_apply]

theorem view (q₀ : Challenge τ A c L J l v d old newer labels b o z x K M)
    (p₀ : ν.place = τ.place)
    (q : Bank.Good (destination ν s out) (Descent.initial (source τ z x old newer P H) K) b₁)
    (f : Peak.Fit (source τ z x old newer P H) (destination ν s out) G
      (Descent.initial (source τ z x old newer P H) K) b₁)
    (e : Exterior (currentPin n z) (evalAt n z.1.1.1.2) K) :
    let z' := b₁.state
    let R := transport b₁.change K
    ∃ N, Roots (Recording.label τ) (currentPin n z') (shade n z')
      (evalAt n z'.1.1.1.2) (piles n z') R N ∧
      Pulls b₁.change N (Gauge.relabel M G) ∧
      Carries (evalAt n z.1.1.1.2) (evalAt n z'.1.1.1.2) b₁.change ∧
      readable n out.1 = Uncut.change R N ∧
      readable n out.1 = transport G (readable n x) ∧
      Exterior (currentPin n z') (evalAt n z'.1.1.1.2) R := by
  obtain ⟨V,u₀⟩ := q.holds
  obtain ⟨N,r,m⟩ := u₀.table
  have r₀ := roots_of_level r
  have y₀ : Recording.label (destination ν s out).task = Recording.label τ := by
    funext i
    simp only [destination,Recording.label,Reprice.Task.name,Reprice.Task.snd,p₀]
  rw [y₀] at r₀
  obtain ⟨M',N',h₀⟩ := f.matchable
  unfold Peak.Match at h₀
  have b := h₀.link
  have y : M' = M := Leaflet.unique h₀.old q₀.roots h₀.binary
  have y' : N' = N := Leaflet.unique h₀.new r₀ h₀.binary
  rw [y,y'] at b
  have m' : readable n out.1 = Uncut.change (transport b₁.change K) N := m.symm
  refine ⟨N,r₀,b,u₀.prices,m',?_,u₀.exterior (z:=z) e⟩
  rw [m',b.change,Gauge.relabel_chart,q₀.physical]


end NR15.Shoal
