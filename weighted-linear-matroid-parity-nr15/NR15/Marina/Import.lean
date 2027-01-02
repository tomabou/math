import NR15.Bar.File
import NR15.Chart.Spin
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

variable [NeZero n]
theorem recorded (y : Bar.File τ z₀ x d)
    (h : Recorded A J (Branched.layout τ) x D₀)
    (b : Holds A w L J S (Branched.layout τ) d v l x) :
    Recorded A J (Branched.layout τ) (prior n z₀ x).1
      (Chart.update p n v l.1 (slips z₀) x.2 D₀) := by
  obtain ⟨K₀,M,u,r⟩ := y.forest
  obtain ⟨α,m⟩ := detach y.width y.proper u y.separate y.leaf y.side r
  have tw := y.twin
  obtain ⟨P₀,A₀,H₀,c,_,_,r⟩ := m.saved
  obtain ⟨xs,q,_,u,β,Q₀,k,z,_⟩ := Spin.Fold.ByOwner.forest c (Retie.sign_odd _)
  obtain ⟨γ,B,W,e,y,p₀,r₀⟩ := Spin.Fold.ByOwner.strip k (Retie.sign_odd _)
  have u₀ : Branched.Aligned (Branched.layout τ) β := ⟨z.zone.trans m.sites.zone,fun V => z.edge (m.sites.closed V)⟩
  have j := Reduce.stack u (m.size.trans q.symm)
  have w₀ := Layout.peers k u₀
  have v₀ := Reduce.Peel.gather (π:=fun i => x.2 i.val) j w₀ (p₀:=x.2) (fun _ => rfl)
  obtain ⟨_,b₀⟩ := b.peeled tw u₀ k y p₀ r₀ r v₀
  apply h.change b.names b.mask v₀ w₀
  obtain ⟨C,side,_,f,_⟩ := b.form
  have t₁ : Branched.Twin (Branched.layout τ) (signs side) := by
    rw [← show (fun i : Fin n => x.1.2.1 i.val) = side from funext f.color]
    exact tw
  rw [← b₀]
  have z₀ := p₀.expansion w₀ f.graded (Layout.same_side t₁)
  rw [← same_board f] at z₀
  rw [z₀,← r,r₀]
  exact p₀.cuts (B.trans (Spin.pairing H₀))


end NR15.Marina
