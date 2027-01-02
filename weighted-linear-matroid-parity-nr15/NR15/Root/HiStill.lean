import NR15.Root.HiCurtain
import NR15.Root.HighLocal
import NR53.TieLabMidPages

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

structure FrameOn (d : Gap (Fin n)) (z : Cabinet F) (K : Matrix (Fin n) (Fin n) F) :
    Prop where
  same : ∀ i j, currentPin n z i = currentPin n z j → d.val i j = 0
  edge : ∀ i j, currentPin n z i ≠ currentPin n z j → K i j ≠ 0 →
    d.val i j ≤ evalAt n z.1.1.1.2 i + evalAt n z.1.1.1.2 j

theorem FrameOn.move (u : FrameOn d₁ z₀ C)
    (g : Internal (currentPin n z₀) D)
    (h : Carries (evalAt n z₀.1.1.1.2) Q D)
    (e : currentPin n z₀ i ≠ currentPin n z₀ j)
    (w : transport D C i j ≠ 0) : d₁.val i j ≤ Q i + Q j := by
  obtain ⟨a,b,m,l,t⟩ := transport_trace w
  have v := g _ _ m
  have y := g _ _ l
  rw [Gap.congr (u.same _ _ v),d₁.symm,Gap.congr (u.same _ _ y),d₁.symm]
  exact (u.edge _ _ (by rwa [← v,← y]) t).trans (add_le_add (h _ _ m) (h _ _ l))

def Follows (g : Fin n → Fin n) (R : Fin n → Fin n) :=
  ∀ i j, R i = R j → g i = g j

structure FixedTags (g : Fin n → Fin n) (τ : Reprice.Task (Ordinary.Name p S) n)
    (pack : Package F) : Prop where
  root : ∀ i, pack.1.root i.val = (Recording.label τ i).val
  leg : Names (layout τ) pack.2.1
  pin : Follows g (Recording.label τ)

theorem FixedTags.post (tag : FixedTags μ τ pack)
    (u₀ : Supports A w L J S l ν' pack β q P₀ A₀ H) :
    realm ν' = realm τ ∧ Recording.label ν' = Recording.label τ := by
  have e : (layout ν').leg = (layout τ).leg := by
    funext ⟨i,b⟩
    cases b
    · exact Fin.ext ((u₀.listed.tip _).symm.trans (tag.leg.tip _))
    exact Fin.ext ((u₀.listed.other _).symm.trans (tag.leg.other _))
  exact ⟨congrArg Set.range e,funext (fun i => Fin.ext ((u₀.label i).symm.trans (tag.root i)))⟩

theorem from_cut (w : cut c C i j ≠ 0) : c i.val = 0 ∧ c j.val = 0 ∧ C i j ≠ 0 := by
  rw [cut,Matrix.of_apply] at w
  split at w
  · next h => exact ⟨h.1,h.2,w⟩
  contradiction

structure Bridge (τ : Reprice.Task (Ordinary.Name p S) n)
    (g : Fin n → Fin n) (P : Fin n → ℤ) (K : Matrix (Fin n) (Fin n) F)
    (x : Tableau F) (f : Replace.Packet F) (α : Spin.Structure (Fin n))
    (Q : Fin n → ℤ) (D : Matrix (Fin n) (Fin n) F) : Prop where
  keyed : Keyed α g
  zone : α.zone = realm τ
  carries : Carries P Q D
  internal : Internal g D
  size : f.1 = α.nodes
  recorded : ∃ Y B, Kept (orderTag n f).Known true 0 α (leafValues n x) Q (shades n x) Y B
  raw : readable n x = Uncut.change (transport D K) (Old.basis n f f.1)
  other : ∀ i ∉ α.zone, Q i = leafValues n x i

end Logbook
end NR15.Root.High
