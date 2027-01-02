import NR15.Root.HiBegin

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

def ready (n r p : ℕ) (z : Depot F) (v : Addr) (l u : Ordinary.Answer) (x : Tableau F) :=
  (refresh (bundle n r p z v l u x)).1

structure Change (n : ℕ) (f : Replace.Packet F) (g : Replace.Packet F) (d : ℕ) : Prop where
  shadow : Shadow n f g d
  width : ∀ i : Fin n, count g i g.1 ≤ count f i f.1 + d

namespace Source
variable (d₁ : Source A w L J S l u z x v τ B s α) (c₀ : Masks u J S)
  (e₀ : Tight A w L J S J S)
include d₁ c₀ e₀

local notation "t₀" => Restart.normalized z x
local notation "Y" => ready n r p z v l u x

theorem pass (h : Initial (proxy (Prod.fst t₀) (Prod.snd t₀)) n I) :
    Passage n (Prod.snd t₀) (Refill.File.tape Y) I := by
  obtain ⟨β,b₀⟩ := d₁.reduce.2.1
  have g₀ := d₁.reduce.1
  obtain ⟨q',r',_⟩ := b₀.change g₀ c₀ e₀
  exact d₁.align.transfer (lic r'.1) (transition_pass b₀ g₀ c₀ e₀ h) h.1

theorem passage (G : Guide n f (initialArchive z) x o)
    (w₀ : Cedar.Legal n f) :
    Passage n (Prod.snd t₀) (Refill.File.tape Y) (Used n f (Prod.snd t₀) (o+1)) := by
  obtain ⟨β,b₀⟩ := d₁.reduce.2.1
  apply d₁.pass c₀ e₀
  have y : (Restart.normalized z x).1 = (Reduce.Peel.clean n x (initialArchive z)).1 := by
    rw [Restart.normalized,d₁.filed.length]
  rcases d₁.arc with a|a <;> exact G.initial w₀ a y d₁.reduce.2.2.2.1 (lic b₀)

theorem change (G : Guide n f (initialArchive z) x o) (w₀ : Cedar.Legal n f)
    (u₀ : Marked n (Refill.File.tape Y) (Refill.File.count Y))
    (h : ∀ i : Fin n, count (initialArchive z) i (initialArchive z).1 ≤ count f i f.1 + o) :
    Change n f (Refill.File.tape Y) (o+1) := by
  obtain ⟨β,b₀⟩ := d₁.reduce.2.1
  have a := d₁.passage c₀ e₀ G w₀
  have r := d₁.reduce.2.2.2.1
  refine ⟨a.apply (G.erased r (lic b₀)) u₀,?_⟩
  intro i
  exact (a.total i).symm.le.trans ((shrink r i).trans ((h i).trans (Nat.le_succ _)))

end Source
end Logbook
end NR15.Root.High
