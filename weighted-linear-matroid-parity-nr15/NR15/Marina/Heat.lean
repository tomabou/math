import NR15.Marina.Import
import NR15.Tier.SrFresh
import NR15.Tier.UfRenew
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Marina

open NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open NR53.Wedge NR53.Wedge.Spin.Fold NR53.Phys
variable {q : Fin n → F × F} {xs : List (Slip F (Fin n))}
    {μ : Fin n → Fin n} {i : Fin n} {f : Fin n → F}

open NR53.Front NR53.Branched.Reduce NR53.Branched.Reduce.Peel
variable [DecidableEq F] {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {w : Fin p → ℤ} {L : Prices r h}
  {α : Spin.Structure (Fin n)} {m₀ : Bool} {t : Replace.Packet F}
  {D₀ : Marks F} {q₀ : Fin n → ℤ} {E : Chart.Change F p}
  {t₀ : Reduce.Peel.State F}



open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew
variable {τ : Reprice.Task (Ordinary.Name p S) n} {z₀ : Cabinet F}
  {c : Fin p → ℤ} {o k : ℕ} {I : Type*}

open NR53.Phys.Uncut NR53.Repair.Actual.Forest NR53.Phase NR53.Substitute.Pool
open NR15.Flag.PairGauge
variable [NeZero n] {s : Raise.Batch F} {solver : Sparse.Input F → Sparse.Stage F}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

theorem convert_marks (t₁ : BoardReady τ A (s.oldCost p c) L J l s α q₀ B₀)
    (u₁ : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (m : exposedPairs s (Branched.layout τ)) (issuer : Issuer F) (g : HotSolves solver)
    (h₀ : Recorded A J (Branched.layout τ) s.start D₀) :
    Recorded A J (Branched.layout τ) (s.changes solver).1 (s.hot_revise solver l.1 D₀) := by
  obtain ⟨_,_,_,_,G,_,_,e⟩ := t₁.hot_renewed u₁ m issuer g
  unfold Raise.Batch.hot_revise
  rw [t₁.count]
  refine marked h₀ t₁.holds.names t₁.holds.mask e.joined.motion.gauge ?_ e.joined.rows e.chart
  intro i
  have o : (Branched.layout τ).unit i ∉ α.zone := by
    rw [t₁.sites.zone]
    rintro ⟨j,hj⟩
    exact (Branched.layout τ).apart _ _ hj
  obtain ⟨w,_,b⟩ := e.joined.rows ((Branched.layout τ).unit i)
  funext k
  simp [b,((t₁.prepared u₁ m).hot_free issuer g _ o).2]

end NR15.Marina
