import NR15.Bar.File

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bar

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

structure Room (n d b R N H : ℕ) : Prop where
  wide : 13*(n+1) ≤ N
  floor : H*H ≤ N
  setup : n+8*d+5 ≤ N
  rank : 8*d+5 ≤ H*H
  tall : 4*(2*(b+1))+5+R ≤ H

structure Count (n N t : ℕ) (z : Cabinet F) : Prop where
  clips : tickets (deposit z) ≤ 165*(t+1)*N*logFactor N
  depth : logFactor (Roll.depth (Roll.layer z)) ≤ 8*logFactor N

theorem end_count (g : Measured n t z) (a : (Repair.printed z).1.1 = n)
    (v : runsReady (deposit z)) (e : 13*(n+1) ≤ N) (h : t ≤ 16*N) :
    Count n N t z := by
  have d := g.depth_cost a e h
  refine ⟨(g.reads a v).trans ?_,d⟩
  calc
    _ ≤ (11+8*t)*N*(8*logFactor N) := by gcongr;omega
    _ = ((11+8*t)*8)*N*logFactor N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem prior_count (g : Books z (currentPin n z') (piles n z'))
    (p₀ : Proper n z) (p₁ : Proper n z') (l : (Repair.printed z).1.1 = n)
    (m : (Repair.printed z').1.1 = n)
    (v : runsReady (deposit z)) (v' : runsReady (deposit z')) (e : Count n N t z) :
    Count n N t z' := by
  refine ⟨le_trans ?_ e.clips,(logFactor_mono (g.depth_total l m)).trans e.depth⟩
  rw [ticket_value v,ticket_value v']
  change Collect.Rapid.units (Repair.printed z').1.1 (Roll.layer z') ≤
    Collect.Rapid.units (Repair.printed z).1.1 (Roll.layer z)
  rw [l,m]
  exact g.charge p₀ p₁ l m


end NR15.Bar
