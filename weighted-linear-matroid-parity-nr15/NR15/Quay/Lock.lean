import NR15.Shore.Base
import NR15.Crag.Protect
import NR15.Root.HiPassport
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Quay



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

open NR53.Skew NR53.Substitute.Pool
open NR15.Contact
variable {N : Matrix (Fin n) (Fin n) F} {V : Selection p} {cost : Fin p → ℤ}


theorem lock [NeZero n]
    (r₀ : Branched.Full A (markedCost cost J) L J S l (z,x,v) d₀)
    (c₀ : Rounds.Summed z) (pass : Passport n r p z x v)
    (g₀ : NR53.Feasible A (markedCost cost J) L J S)
    (g₁ : Root.NoNeutral A (markedCost cost J) L J S)
    (g₂ : NR53.Feasible A (markedCost cost K) L K T)
    (g₃ : Root.NoNeutral A (markedCost cost K) L K T)
    (e₀ : Tight A (markedCost cost J) L J S K T)
    (m : Names a v)
    (y : Principal (a.used (J ∆ K) T).reverse (readable n x) N) :
    Crag.Stable (Branched.start z 0) (readable n x) N (a.domain (J ∆ K) T) := by
  obtain ⟨n',τ,C,s,h,g,_,j⟩ := r₀.shared
  have t : n' = n := h.filed.length.symm.trans pass.size
  subst n'
  obtain ⟨M,_,_,_,_,_,_,_,_,_,_,k⟩ := r₀.ready
  have p : M = n := k.length.symm.trans pass.size
  subst M
  obtain ⟨α,b,_⟩ := h.archive k j pass.prices
  cases namesUnique g.names m
  obtain ⟨form,enc⟩ := Contact.holds g
  have clr : leafBits n x = rowBits n z.1.1.1.1.2 := by
    ext i
    exact Bool.eq_iff_iff.mpr $ (parity h.filed j i).trans decide_eq_true_iff.symm
  rw [clr] at enc
  have u := Lith.unseen b enc g₀ g₁ g₂ g₃ form e₀ g.cost y
  obtain ⟨_,s⟩ := pass.archive
  apply Crag.protect u (catalog r₀ c₀ pass.size) s _ pass.prices pass.sums pass.depth
  intro i h
  obtain ⟨⟨j,b⟩,rfl⟩ := pass.real _ _ g.names i h
  rw [pass.label _ _ g.names j b ((by decide : 0 < 3).trans h)]
  cases b
  · change _ = (τ.snd (τ.name (τ.fst (.inl j)))).val
    rw [τ.left];rfl
  change _ = (τ.snd (τ.name (τ.snd (.inl j)))).val
  rw [τ.right];rfl


end NR15.Quay
