import NR15.Shore.Record
import NR15.Domino.Wires
import NR15.Cone.Commit
import NR15.Root.HiCensus
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shore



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
variable {a₁ : Layout p T m}
  {C : Matrix (Fin n) (Fin n) F}


open NR15.Tangent NR15.Wade NR15.Root.High.Logbook
open NR15.Cone
set_option maxHeartbeats 1500000
variable [NeZero n] [NeZero m]

open NR53.Phys.Bands NR15.Root.High
local notation "Y₀" => sheet r p z v l u x
local notation "U₀" => removed n x (initialArchive z)
local notation "W₀" => rejoin (along Y₀)
local notation "tree₀" => Branched.start z 0


theorem old (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (g₀ : anchored z) (o : Mast.Wide z) (u₀ : Canonical z) (c₀ : Cedar.Unique z)
    (dim : z.1.1.1.1.1 = n) (r₀ : Rounds.Summed z) :
    Catalog n (tree₀) (U₀).2 ∧ leafValues n (U₀).1 = leafPrice n (tree₀) := by
  have y := Cone.seed a₀ g₀ o u₀ c₀ dim
  have a := Logbook.sound a₀ g₀ dim
  obtain ⟨n',τ,C,s,h,g,_,m⟩ := a₀.shared
  have t : n' = n := h.filed.length.symm.trans dim
  subst n'
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have p : N = n := k.length.symm.trans dim
  subst N
  unfold Mast.Wide at o
  rw [dim] at o
  obtain ⟨xs,q,b⟩ := Mast.collected h k a o
  have v₀ := Logbook.catalog a₀ r₀ dim
  have e₀ := Pine.after_clean (c₀ n dim) q b x
  have e₁ := (Shoal.trim b q τ x).2
  exact ⟨⟨y.right.legal.valid y.right.sorted,
    fun i => (e₀ i).symm.trans (v₀.read i)⟩,e₁.trans (funext (Logbook.quote a₀ dim))⟩

theorem commit (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (g₀ : anchored z) (o : Mast.Wide z) (u₀ : Canonical z) (c₀ : Cedar.Unique z)
    (dim : z.1.1.1.1.1 = n) (c : Masks u K T) (e₀ : Tight A w L J S K T)
    (dim' : (resume Y₀).1.1.1.1.1.1.1 = m)
    (n₀ : Names a v) (names : Names a₁ (resume Y₀).1.2.2)
    (reg : Middle.Proper m (Branched.start (resume Y₀).1.1 0))
    (label : ∀ i, Contact.address (sent Y₀) i.val = (e i).val)
    (r₀ : Rounds.Summed z) :
    Catalog n (tree₀) (U₀).2 ∧
    Record e (U₀).2 (a.domain (J ∆ K) T) (leafPrice n (tree₀)) (touch a₁ (J ∆ K)) (W₀) := by
  obtain ⟨r₂,t⟩ := old a₀ g₀ o u₀ c₀ dim r₀
  have b := seed a₀ g₀ o u₀ c₀ dim
  obtain ⟨τ,C,s,α,p₂,q,h,co,v₀⟩ := b.record
  have aeq := Contact.namesUnique n₀ h.names
  have y : sent Y₀ = request r p z v u
      (transition (revision n r p v l u (U₀).1,(U₀).2)) := by
    rw [sent_eq,Restart.normalized,dim];rfl
  refine ⟨r₂,?_⟩
  rw [aeq,← t]
  change Record _ _ _ _ _ (refolded (copy (sent Y₀)) (clips Y₀))
  change (refolded (copy (sent Y₀)) (clips Y₀)).1.width = m at dim'
  change Names _ (refolded (copy (sent Y₀)) (clips Y₀)).2.1 at names
  change Middle.Proper m (Branched.start (convert (refolded (copy (sent Y₀)) (clips Y₀))).1 0) at reg
  rw [y] at dim' names reg label ⊢
  exact record c e₀ p₂ q h co b.right dim' names reg label


end NR15.Shore
