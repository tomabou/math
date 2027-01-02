import NR15.Shore.Place
import NR15.Contact.Relabel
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
local notation "D₀" => (revision n r p v l u x,f)
local notation "Y₀" => transition D₀
local notation "R₀" => request r p z v u Y₀
local notation "F₀" => refolded (copy R₀) S₀


theorem record (c₀ : Masks u K T) (e₀ : Tight A w L J S K T) (g₀ : Branched.Filed τ C s z)
    (b : Archived (layout τ) α q x θ f)
    (h₀ : Holds A w L J S (layout τ) d v l x)
    (co : Restart.Colors τ x) (w₀ : Cone.Exact n x f)
    (dim : (F₀).1.width = m) (names : Names a₁ (F₀).2.1)
    (reg : Middle.Proper m (Branched.start (convert F₀).1 0))
    (label : ∀ i, Contact.address R₀ i.val = (e i).val) :
    Record e f ((layout τ).domain (J ∆ K) T) (leafValues n x) (touch a₁ (J ∆ K)) (F₀) := by
  obtain ⟨unit,t₀,gray⟩ := co
  have loc := locates (y:=Y₀) g₀ h₀.names c₀ e₀.sub
  have lit (j : ↥T) : (Y₀).1.1.2.1 (((layout τ).restrict e₀.sub).unit j).val = true :=
    (Restart.stable h₀ c₀ e₀ (not_unit _ _ e₀.sub j)).trans (unit _)
  have gray' (j : ↥T) : (Y₀).1.1.2.1 (injectName τ e₀.sub (.inr j,true)).val = t₀ :=
    (Restart.stable h₀ c₀ e₀ (not_gate τ _ _ ⟨j.val,e₀.sub j.property⟩)).trans (gray _)
  obtain ⟨m',ν',e',t,_⟩ := loc.place lit ⟨t₀,gray'⟩ w K
  have dx : (refolded (copy R₀) S₀).1.width = m' := t.assigned.size
  have eq : m' = m := dx.symm.trans dim
  clear dx
  subst m'
  have a : e' = e := by
    exact Function.Embedding.ext fun i => Fin.ext ((t.assigned.label i).symm.trans (label i))
  subst e'
  exact placed c₀ e₀ b h₀ w₀ t names reg


end NR15.Shore
