import NR15.Shoal.Trim
import NR15.Shoal.Area
import NR15.Mast.Read
import NR15.Shoal.Desk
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

open NR15.Ridge NR53.Phys.Bands NR53.Branched.Rescan.Period

theorem plain {z' : Cabinet F} (d₀ : Exposed n d z u)
    (q : Books z' (currentPin n z) (piles n z))
    (e : Desk τ z x u B)
    (v : shade n z = shade n z')
    (w : Thick (deck n z)) :
    ∃ xs, Reduce.Stack n (slips z) xs ∧ Mast.Plain xs := by
  have r := e.roots
  have k : Bands.Ordered n z := by
    intro i
    have b := q.order _ (r.fixed i)
    rw [← v] at b
    exact b
  have f : Level.Own z n := d₀.proper
  obtain ⟨P,m⟩ := r.shelfFamily
  exact Mast.recordAt (T:=P) ⟨f,k⟩ (broad f k w) r.valid e.separate.closed
    e.separate.flat r.fixed (Middle.shown d₀.width d₀.proper) (fun _ x => m _ x.2)

theorem prior_clean {z' : Cabinet F} (d₀ : Exposed n d z u)
    (q : Books z' (currentPin n z) (piles n z))
    (e : Desk τ z x u B)
    (v : shade n z = shade n z')
    (w : Thick (Meter.system u)) :
    changeOf τ x (slips z) = 1 ∧ leafValues n (prior n z x).1 = leafValues n x := by
  have h : deck n z = Meter.system u := by
    unfold Ridge.deck Meter.system
    rw [d₀.owner,d₀.pile]
  obtain ⟨xs,a,g⟩ := plain d₀ q e v (h.symm ▸ w)
  exact trim g a τ x


end NR15.Shoal
