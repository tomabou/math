import NR15.Root.HiVoid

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

variable {bit : Mem Bool} {Y : Grid F}

structure Before (τ : Reprice.Task (Ordinary.Name p S) n)
    (z : Cabinet F) (x : Tableau F) (C : Matrix (Fin n) (Fin n) F)
    (P : Fin n → ℤ) (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  width : (Repair.printed z).1.1 = n
  proper : Middle.Proper n z
  separate : Separate (realm τ) (currentPin n z) (piles n z)
  roots : Roots (Recording.label τ) (currentPin n z) (shade n z) P (piles n z) C M
  price : P = evalAt n z.1.1.1.2
  leaf : leafValues n x = leafPrice n z
  side : readColors n x = shade n z
  board : readable n x = Uncut.change C M
  twin : Branched.Twin (layout τ) (shades n x)

set_option maxHeartbeats 980000 in
theorem emit (b : Before τ z₀ x C P M) (h : Holds A w L J S (layout τ) d v l x)
    (q : ∀ i : Fin n, bit i.val ≠ true) :
    let t := prior n z₀ x
    ∃ α Q D, Bridge τ (currentPin n z₀) (evalAt n z₀.1.1.1.2) C t.1
      (voidJob n t.2 t.1 bit Y).refreshed α Q D := by
  dsimp only
  have w := b.roots
  rw [b.price] at w
  obtain ⟨α,i⟩ := detach b.width b.proper w b.separate b.leaf b.side b.board
  obtain ⟨_,⟨β,m⟩,r,_,_,_⟩ := strip i h b.twin
  have k := keyed m.tags b.proper
  refine ⟨β,?_⟩
  apply by_void (Y:=Y) m b.twin k q
  rw [r,b.board,Gauge.relabel_chart]

theorem blank_bit (h : Holds A w L J S a d v l x) (c : Masks u J S) :
    ∀ i : Fin n, bits (realSwitch ((p,r,n),v,l,u)) i.val ≠ true := by
  intro i e
  exact Cedar.unchanged a J i (List.mem_append_left _ ((h.names.real_bits h.mask c i).mp e))

end Logbook
end NR15.Root.High
