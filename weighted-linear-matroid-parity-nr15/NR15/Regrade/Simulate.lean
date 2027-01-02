import NR15.Regrade.Bill
import NR15.Regrade.Read
import NR15.Snow.Base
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

variable {m₀ : ℕ} {twin : Grid F × Grid F} {row : Grid F}
local notation "input₀" => Snow.loaded n d labels out₀ twin row

include v₀ in
set_option maxHeartbeats 1250000 in
theorem simulate (y₀ : 0 ≤ δ) (a : Ascent.Shape X₀ g₀ N m₀ j₀)
    (b : Handoff.Twin d n (transport D u.matrix) twin)
    (c₀ : Mouth.Lists row n R (Bank.Signals D u.rows))
    (p₀ : 0 ≤ μ) (p₁ : Deposit.multiplier δ N R j₀ ≤ μ) :
    ∃ b₁, ∃ Z₁ : Chain.Desk F, ∃ T, Result τ A c L l v d old newer labels z x K P R t s₀ solver ν G b₁ ∧
      Frost.Snapshot b₁.state Z₁.1 ∧ Handoff.Twin d n (Bank.surface init₀ b₁) Z₁.2.1 ∧
      Mouth.Lists Z₁.2.2 n R b₁.rows ∧ Flake.rebuild δ ((book,k),input₀) Z₁ T ∧
      Duration P z b₁.state μ T (Deposit.cost X₀ N m₀ (extra p old newer)) n := by
  have f : Bank.Good g₀ u low₀ := v₀.floor.good 0 (fun _ _ => 0)
  obtain ⟨v₁,r⟩ := f.holds
  obtain ⟨M₁,e,_⟩ := r.table
  let y₁ : Chain.Desk F := ((low₀).state,twin,row)
  have s : Chain.Filled d R u low₀ y₁ := ⟨rfl,b,c₀⟩
  have l : Flake.Same y₁ input₀ := ⟨Snow.base e b.fst,rfl⟩
  obtain ⟨b₁,Z₁,T,u₁,v₂,w,q⟩ := ascend v₀ y₀ a s p₀ p₁
  obtain ⟨z₁,m,h⟩ := Flake.Same.rise w l
  have e₁ := h.snap
  rw [v₂.1] at e₁
  refine ⟨_,_,_,u₁,e₁,?_,?_,m,q⟩
  · rw [← h.rest];exact v₂.2.1
  rw [← h.rest];exact v₂.2.2

include v₀ in
theorem Trip.setup (a : 10*n+1 ≤ j₀) (h : 8*d+5 ≤ H*H) :
    FormReady n d out₀ ∧ Snow.tax n d out₀ ≤ (Bar.charge j₀ H 0:ℝ) ∧
    logFactor (out₀).2.2.1.1 ≤ logFactor j₀ := by
  have w := v₀.floor.duty
  have p : (out₀).2.2.1.1 ≤ 6*d := w.pages
  have q : (clip n d (out₀).1 (out₀).2.1).count ≤ 10*n := w.count
  refine ⟨w.status,?_,?_⟩
  · exact (Restart.translate_mono (n:=n) le_rfl q (show (out₀).2.2.1.1 ≤ 6*d+2 by omega)).trans
      (Bar.stripe a h)
  apply logFactor_mono
  obtain ⟨_,_,r⟩ := v₀.job.ready
  have l : d ≤ n := r.bound
  exact p.trans (by omega)


end NR15.Regrade
