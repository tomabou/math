import NR15.Cone.Beacon
import NR15.Cone.Past
import NR15.Firth.Record
import NR15.Cone.Commit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false


open NR53.Repair.Actual.Middle
variable {N H R₀ : ℕ} {grid : Grid F}
local notation "Y₀" => sheet r p z v l u x

set_option maxHeartbeats 1800000 in
theorem certified (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (g₀ : anchored z) (o : Mast.Wide z) (u₀ : Canonical z) (c₀ : Cedar.Unique z)
    (p₀ : 0 < p) (c : Masks u K T) (e : Tight A w L J S K T)
    (f₀ : NR53.Feasible A w L J S) (n₀ : Root.NoNeutral A w L J S)
    (read : Firth.Opened z.1.1.1.1.1 z.1.1.1.1.2 b R₀ N H (Branched.start z 0) x)
    (shown : Window.Displays z.1.1.1.1.1 z grid) :
    Firth.Permit Y₀ N H (qp J K) ∧
    ∀ (m : ℕ) [NeZero m] (a₁ : Layout p T m),
      Passed m a₁ (J ∆ K) (rejoin (along Y₀)) (Contact.rows (sent Y₀)) (Firth.route H Y₀ grid) := by
  letI : NeZero z.1.1.1.1.1 := ⟨(Mast.positive a₀ p₀).ne'⟩
  have y := seed a₀ g₀ o u₀ c₀ rfl
  obtain ⟨τ,C,s,α,t,q,h,co,v₀⟩ := y.record
  have d := beacon a₀ rfl c e f₀ n₀ read shown y.right q h v₀
  refine ⟨⟨inferInstanceAs (NeZero z.1.1.1.1.1),_,d.copy.given d.given⟩,?_⟩
  have a : Rebuilt A w L K T u (rejoin (along Y₀)) :=
    Rebuilt.refold (U:=copy (sent Y₀)) (S₀:=clips Y₀) (after_press a₀ c e).1
      (pressOK a₀ g₀ c e).clipped.1
  intro m _ a₁
  change Rebuilt A w L K T u (refolded (copy (sent Y₀)) (clips Y₀)) at a
  change Passed m a₁ (J ∆ K) (refolded (copy (sent Y₀)) (clips Y₀)) _ _
  unfold Firth.route
  rw [sent_eq] at a ⊢
  exact past c e t q h co v₀ y.right d a


end NR15.Cone
