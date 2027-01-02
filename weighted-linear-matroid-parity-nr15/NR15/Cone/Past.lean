import NR15.Cone.Launch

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
variable [NeZero n] [NeZero m] {a₁ : Layout p T m}
  {C U : Matrix (Fin n) (Fin n) F}
  {V : Matrix (Fin m) (Fin m) F} {R₁ : Grid F × Grid F}

variable {N H Q : ℕ} {mask : Mem Bool} {grid : Grid F}
open NR53.Skew

def Passed (m : ℕ) [NeZero m] (a : Layout p T m) (V : Selection p) (U : Package F)
    (d : ℕ) (r₀ : Grid F × Grid F) :=
  U.1.width = m → Names a U.2.1 → Middle.Proper m (Branched.start (convert U).1 0) →
    Regrade.PartialRead m d (Branched.start (convert U).1 0) (convert U).2.1 (touch a V) r₀

local notation "D₀" => (revision n r p v l u x,f)
local notation "Y₀" => transition D₀
local notation "R₀" => request r p z v u Y₀

set_option maxHeartbeats 1750000 in
theorem past (c : Masks u K T) (e : Tight A w L J S K T) (g : Branched.Filed τ C s z)
    (b : Archived (layout τ) α q x θ f)
    (h₀ : Holds A w L J S (layout τ) d v l x)
    (co : Restart.Colors τ x) (s₀ : ∀ i : Fin n, x.1.2.1 i.val = true ↔ i.val < d)
    (w₀ : Exact n x f) (paid : Lamps n d N H Q x f (touch (layout τ) (J ∆ K)) mask grid) (a₀ : Rebuilt A w L K T u (refolded (copy R₀) S₀)) :
    Passed m a₁ (J ∆ K) (refolded (copy R₀) S₀)
      (Contact.rows R₀) (Arch.run (instruction (revision n r p v l u x))
        (sentRows n d H x f mask grid) (Contact.order R₀)) := by
  obtain ⟨_,h,_⟩ := b.change h₀ c e
  obtain ⟨unit,t₀,gray⟩ := co
  have loc := locates (y:=Y₀) g h₀.names c e.sub
  have lit (j : ↥T) : (Y₀).1.1.2.1 (((layout τ).restrict e.sub).unit j).val = true :=
    (Restart.stable h₀ c e (not_unit _ _ e.sub j)).trans (unit _)
  have gray' (j : ↥T) : (Y₀).1.1.2.1 (injectName τ e.sub (.inr j,true)).val = t₀ :=
    (Restart.stable h₀ c e (not_gate τ _ _ ⟨j.val,e.sub j.property⟩)).trans (gray _)
  obtain ⟨m',ν',e',t,_⟩ := loc.place lit ⟨t₀,gray'⟩ w K
  intro dim names reg
  have dx : (refolded (copy R₀) S₀).1.width = m' := t.assigned.size
  have eq : m' = m := dx.symm.trans dim
  clear dx
  subst m'
  have s' : Sorted n (Y₀).2.1 := Sorted.job (D:=compileJob D₀) w₀.sorted
  obtain ⟨V₀,ht,hv⟩ := launch (S₀:=S₀) c e h₀ b s₀ t paid
  have v₂ := spared b h₀ c e w₀
  exact prepared (m:=m) (R:=R₀) (S₀:=S₀) (J:=J ∆ K) (a₁:=a₁) (a:=layout τ)
    (e₀:=e.sub) (x:=x) (f:=f) t h.1 (b.played h₀ c e) s'
    (unaffected b h₀ c e s₀) v₂.2 v₂.1 a₀ names reg ht hv


end NR15.Cone
