import NR15.Current.Arrive
import NR15.Cone.Commit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Current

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

open NR15.Cone NR15.Root.High.Logbook NR15.Mouth
variable {P P' : Scale} {k₀ : ℕ} {C : Matrix (Fin n) (Fin n) F}


open NR53.Repair.Actual.Middle NR53.Phys.Bands
local notation "Y₀" => sheet r p z v l u x
local notation "U₀" => rejoin (along Y₀)
local notation "V₀" => (resume Y₀).1.1

set_option maxHeartbeats 1350000 in
theorem carried [NeZero n] [NeZero m] (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (g₀ : anchored z) (o : Mast.Wide z) (u₀ : Canonical z) (c₀ : Cedar.Unique z)
    (dim : z.1.1.1.1.1 = n) (dim' : (V₀).1.1.1.1.1 = m)
    (c : Masks u K T) (e : Tight A w L J S K T) (z₀ : Next P P' n m)
    (h₀ : P.2.1 = z.1.1.1.1.2) (h₁ : P'.2.1 = (V₀).1.1.1.1.2) :
    Cargo n m P P' (removed n x (initialArchive z)).2 (U₀).1.tape (J ∆ K).card := by
  have b := seed a₀ g₀ o u₀ c₀ dim
  obtain ⟨τ,C,s,α,t,q,h,co,v₀⟩ := b.record
  have h₂ := h₁.trans (Contact.shape Y₀).2
  have y : sent Y₀ = request r p z v u
      (transition (revision n r p v l u (removed n x (initialArchive z)).1,
        (removed n x (initialArchive z)).2)) := by
    rw [sent_eq,Restart.normalized,dim];rfl
  change (refolded (copy (sent Y₀)) (clips Y₀)).1.width = m at dim'
  change Cargo n m _ _ _ (refolded (copy (sent Y₀)) (clips Y₀)).1.tape _
  rw [y] at dim' h₂ ⊢
  exact deliver z₀ c e t q h co (fun i => (v₀ i).trans (by rw [h₀])) b.right.sorted dim' h₂

variable {H : ℕ}

set_option maxHeartbeats 1400000 in
theorem arrive [NeZero n] [NeZero m] (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (g₀ : anchored z) (o : Mast.Wide z) (u₀ : Canonical z) (c₀ : Cedar.Unique z)
    (dim : z.1.1.1.1.1 = n) (dim' : (V₀).1.1.1.1.1 = m)
    (c : Masks u K T) (e : Tight A w L J S K T) (z₀ : Next P P' n m)
    (h₀ : P.2.1 = z.1.1.1.1.2) (h₁ : P'.2.1 = (V₀).1.1.1.1.2)
    (g₁ : Rounds.Summed z)
    (r₀ : Reduce.Peel.Trace n (initialArchive z) (removed n x (initialArchive z)).2)
    (v₀ : Meter.tall P H (Ridge.deck n (Branched.start z 0))) :
    Meter.tall P' H (Ridge.deck m (Branched.start V₀ 0)) ∧
      Balance.load P' (Ridge.deck m (Branched.start V₀ 0)) ≤
        Balance.load P (Ridge.deck n (Branched.start z 0)) +
          penalty P n H (2*(J ∆ K).card) := by
  obtain ⟨i,X,t,q,b,j⟩ := carried a₀ g₀ o u₀ c₀ dim dim' c e z₀ h₀ h₁
  have p := resumes a₀ g₀ c e
  rw [← t]
  exact (b.step_to (w₀:=U₀) (catalog a₀ g₁ dim) (sound a₀ g₀ dim)
    j dim' (sound p.2.1 p.2.2.1 dim') r₀ z₀ q).shrink v₀


end NR15.Current
