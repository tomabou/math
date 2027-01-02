import NR15.Current.Cargo
import NR15.Cone.Bring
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


variable [NeZero n] [NeZero m]
local notation "D₀" => (revision n r p v l u x,f)
local notation "Y₀" => transition D₀
local notation "R₀" => request r p z v u Y₀
local notation "A₁" => refolded (copy R₀) S₀


set_option maxHeartbeats 1200000 in
theorem deliver (z₀ : Next P P' n m) (c : Masks u K T) (e : Tight A w L J S K T)
    (g : Branched.Filed τ C s z) (b : Archived (layout τ) α q x θ f)
    (h₀ : Holds A w L J S (layout τ) d v l x)
    (co : Restart.Colors τ x) (s₀ : Dark P (leafBits n x))
    (w₀ : Canopy.Sorted n f) (dim : (A₁).1.width = m)
    (d₁ : P'.2.1 = Contact.rows R₀) :
    Cargo n m P P' f (A₁).1.tape (J ∆ K).card := by
  obtain ⟨unit,t₀,gray⟩ := id co
  have loc := locates (y:=Y₀) g h₀.names c e.sub
  have lit (j : ↥T) : (Y₀).1.1.2.1 (((layout τ).restrict e.sub).unit j).val = true :=
    (Restart.stable h₀ c e (not_unit _ _ e.sub j)).trans (unit _)
  have gray' (j : ↥T) : (Y₀).1.1.2.1 (injectName τ e.sub (.inr j,true)).val = t₀ :=
    (Restart.stable h₀ c e (not_gate τ _ _ ⟨j.val,e.sub j.property⟩)).trans (gray _)
  obtain ⟨m',ν',e',t,_⟩ := loc.place lit ⟨t₀,gray'⟩ w K

  have dx : (refolded (copy R₀) S₀).1.width = m' := t.assigned.size
  have eq : m' = m := dx.symm.trans dim
  clear dx
  subst m'
  exact cargo (S₀:=S₀) z₀ c e b h₀ co s₀ w₀ t d₁


end NR15.Current
