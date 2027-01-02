import NR15.Cone.Commit
import NR15.Bridge.Resume
import NR15.Mast.Resume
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


open NR15.Crest NR15.Flag.Renew NR53.Substitute.Pool NR15.Tier.Market
variable {t₀ : Digit.Stage F} {s₀ : Digit.Frame F} {g₀ : ℕ} {o₀ : Root.Output}

variable [NeZero n]

theorem pivotOn (m : Crest.Marked t₀ s₀) (v₀ : Root.Correct t₀ s₀ g₀ o₀)
    (w₀ : Mast.Clean s₀) (b₀ : Canonical (warehouse s₀)) (c₀ : Cedar.Unique (warehouse s₀)) :
    let u := Crest.answer t₀ s₀ o₀
    let y := Crest.pivot t₀ s₀ o₀
    ∀ a₀ : Layout t₀.pairs (chosen t₀.rows u.2) n,
      Digit.width y = n → Names a₀ y.1.2.2.1.2.2 →
      Middle.Proper n (Branched.start (warehouse y) 0) →
      Regrade.Indexed n (Branched.start (warehouse y) 0) y.1.2.2.1.2.1
        (Shoal.hits a₀ s₀.2.1 u.1) := by
  intro u y a₀ h i j
  have p := started (m:=n) (u:=u) (a₁:=a₀) m.stored.full m.stored.ordered w₀ b₀ c₀
    t₀.bounds.2.2.2.1 (masks t₀ u) (m.permitted v₀).changes h i j
  rw [← m.marks] at p
  exact p

end NR15.Cone
