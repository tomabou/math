import NR15.Cone.Seed
import NR15.Cone.Bring
import NR15.Mast.Stature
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
variable [NeZero m] {a₁ : Layout p T m}
local notation "Y₀" => sheet r p z v l u x

set_option maxHeartbeats 900000 in
theorem commit [NeZero n] (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (g₀ : anchored z) (o : Mast.Wide z) (u₀ : Canonical z) (c₀ : Cedar.Unique z)
    (dim : z.1.1.1.1.1 = n) (c : Masks u K T) (e : Tight A w L J S K T) :
    Leads m a₁ (J ∆ K) (rejoin (along Y₀)) := by
  have b := seed a₀ g₀ o u₀ c₀ dim
  obtain ⟨τ,C,s,α,t,q,h,co,v₀⟩ := b.record
  have a : Rebuilt A w L K T u (rejoin (along Y₀)) :=
    Rebuilt.refold (U:=copy (sent Y₀)) (S₀:=clips Y₀) (after_press a₀ c e).1
      (pressOK a₀ g₀ c e).clipped.1
  have y : sent Y₀ = request r p z v u
      (transition (revision n r p v l u (removed n x (initialArchive z)).1,
        (removed n x (initialArchive z)).2)) := by
    rw [sent_eq,Restart.normalized,dim];rfl
  change Rebuilt A w L K T u (refolded (copy (sent Y₀)) (clips Y₀)) at a
  change Leads m a₁ (J ∆ K) (refolded (copy (sent Y₀)) (clips Y₀))
  rw [y] at a ⊢
  exact bring c e t q h co v₀ b.right a

theorem started (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (g₀ : anchored z) (o : Mast.Wide z) (u₀ : Canonical z) (c₀ : Cedar.Unique z)
    (p₀ : 0 < p) (c : Masks u K T) (e : Tight A w L J S K T)
    (dim : (resume Y₀).1.1.1.1.1.1.1 = m)
    (b : Names a₁ (resume Y₀).1.2.2)
    (k : Middle.Proper m (Branched.start (resume Y₀).1.1 0)) :
    Regrade.Indexed m (Branched.start (resume Y₀).1.1 0) (resume Y₀).1.2.1 (touch a₁ (J ∆ K)) := by
  let : NeZero z.1.1.1.1.1 := ⟨(Mast.positive a₀ p₀).ne'⟩
  exact commit (a₁:=a₁) a₀ g₀ o u₀ c₀ rfl c e dim b k


end NR15.Cone
