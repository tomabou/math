import NR15.Cone.Realize
import NR15.Below.Claim
import NR15.Tier.ArPlan
import NR15.Contact.Fit
import NR15.Cone.Warm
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
variable [NeZero n] {N H Q : ℕ} {mask : Mem Bool} {grid : Grid F}
  {D : Postorder.Split.Table} {p₀ : Mem ℕ}

def qp (J K : Selection p) := 16*(J ∆ K).card+8
def rawMask (p r n : ℕ) (v : Addr) (l u : Ordinary.Answer) :=
  bits (realSwitch ((p,r,n),v,l,u))

theorem priced (b : Archived a α q x θ f)
    (g : Holds A w L J S a d v l x) (c₀ : Masks u K T) (j : Tight A w L J S K T)
    (f₀ : NR53.Feasible A w L J S) (n₀ : Root.NoNeutral A w L J S)
    (m₀ : Exact n x f) (y₀ : ∀ i : Fin n, x.1.2.1 i.val = true ↔ i.val < d)
    (u₀ : Hull.Space n d N H (boundPacket n f) D)
    (z₀ : Forest.Splice.Sound n (boundPacket n f,D,p₀))
    (q₀ : Hull.HeightBound (boundPacket n f) D (touch a (J ∆ K)) H) :
    Hull.Given n d N H (qp J K) (boundPacket n f) D p₀
      (touch a (J ∆ K)) (rawMask p r n v l u) := by
  obtain ⟨P,B,H₀,k,i,t,e⟩ := b.stored
  have s := m₀.strong k
  have z : ∀ i ∈ a.cuts T, q i = leafFees n x i := by
    intro i y
    apply b.other
    intro h
    rw [b.sites.zone] at h
    obtain ⟨i',r⟩ := h
    obtain ⟨j,_,v⟩ := a.single.mp y
    exact a.apart _ _ (r.trans v.symm)
  obtain ⟨X,u₁,y⟩ := Below.old_limit (κ:=orderTag n (boundPacket n f)) f₀ n₀ (Contact.holds g).1
    b.sites g.cost j s b.length (sign_odd _) t i e z
  refine ⟨u₀,z₀,g.names.real_bits g.mask c₀,q₀,α,_,q,_,P,B,X,s,b.length,?_,?_,?_⟩
  · intro i _
    have p : x.1.2.1 i.val = rowBits n d i := Bool.eq_iff_iff.mpr ((y₀ i).trans
      (by simp [rowBits]))
    simp only [signs,p]
  · exact fun _ h => u₁.mem_iff.mpr h
  simpa only [qp,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using y


end NR15.Cone
