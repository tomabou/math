import NR15.Root.HiGraft
import NR15.Root.HiScenery
import NR15.Root.HiTicket

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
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

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable {D C G : Matrix (Fin n) (Fin n) F} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {K₀ : Grid F} {root : Fin n → Fin n}

variable {H : Form F (Fin n → F)} {b₀ : ℕ}
  {β γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {Q P : Fin n → ℤ}
  {z₀ : Cabinet F} {d₁ : Gap (Fin n)}
  {ν' : Reprice.Task (Ordinary.Name p S) n}
open NR53.Repair

variable {c₁ : Postorder.Split.Table} {bit : Mem Bool} {Y : Grid F}

local notation "o₁" => office r p z v l u x
local notation "Y₀" => sheet r p z v l u x

set_option maxHeartbeats 1500000 in
theorem dispatch_here (a₀ : Branched.Full A w L J S l (z,x,v) d₀) (b₀ : anchored z)
    (c₀ : Masks u J S) (e₀ : Tight A w L J S J S)
    (size : z.1.1.1.1.1 = n) (g₀ : Respects d₁ (Branched.start z 0)) :
    ∃ τ : Reprice.Task (Ordinary.Name p S) n,
      Delivered τ z.1.1.1.1.2 d₁ (convert o₁).1 ∧
      ∀ i : ↥S, z.1.2 i.val.val = ((layout τ).unit i).val := by
  obtain ⟨τ,B,s,C,M,b,h,j,q⟩ := scenery a₀ size g₀
  obtain ⟨_,_,_,_,m⟩ := source a₀ c₀ e₀ size
  have w := m.align
  have m' := m.rebuild a₀ b₀ c₀ e₀
  have f := unchanged m.reduce.1 c₀ e₀
  have y : sent Y₀ = bundle n r p z v l u x := by rw [sent_eq,size];rfl
  have loc : IdentityAt τ (bundle n r p z v l u x) := identity_at b h.names c₀ (transition (revision n r p v l u (Restart.normalized z x).1, (Restart.normalized z x).2))
  have a : Restart.normalized z x = prior n (Branched.start z 0) x :=
    by rw [Restart.normalized,size];rfl
  have t : o₁ = refolded (copy (bundle n r p z v l u x)) (clips Y₀) := by
    rw [← y];rfl
  refine ⟨τ,?_,b.addr⟩
  rw [t] at m' ⊢
  refine graft (c₁:=clips Y₀)
    (Y:=Branched.gather (Flip.build (instruction (revision n r p v l u (Restart.normalized z x).1))))
    loc w j h q (blank_bit h c₀) m' ?_ ?_ ?_
  · rw [← a]
    exact f.1
  · rw [← a]
    exact f.2
  rw [← a]
  rfl

theorem dispatch_local (a₀ : Branched.Full A w L J S l (z,x,v) d₀) (b₀ : anchored z)
    (c₀ : Masks u J S) (e₀ : Tight A w L J S J S) (size : z.1.1.1.1.1 = n)
    (g₀ : Local L S z) : Local L S (resume Y₀).1.1 := by
  obtain ⟨a,p,q⟩ := (local_rewrite (show Window.axes z = n from size)).mp g₀
  obtain ⟨_,t,e⟩ := dispatch_here a₀ b₀ c₀ e₀ size p
  rw [local_rewrite (show Window.axes (resume Y₀).1.1 = n from t.size)]
  refine ⟨a,t.localizes,?_⟩
  intro i b j c₁ α β u w
  exact q i b j c₁ α β ((e _).trans ((t.unit ⟨i,b⟩).symm.trans u))
    ((e _).trans ((t.unit ⟨j,c₁⟩).symm.trans w))

end Logbook
end NR15.Root.High
