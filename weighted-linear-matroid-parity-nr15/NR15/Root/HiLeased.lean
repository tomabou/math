import NR15.Root.HiLatched
import NR15.Root.HiArrival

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

open NR15.Root.High.Tuning
variable {heads : Mem ℕ}

theorem leased (b : Imported τ α (evalAt n z₀.1.1.1.2) (Repair.printed z₀).2.1 x f N)
    (u : Roots (Recording.label τ) (currentPin n z₀) (shade n z₀)
      (evalAt n z₀.1.1.1.2) (piles n z₀) C M)
    (t : Separate (realm τ) (currentPin n z₀) (piles n z₀))
    (p₀ : Middle.Proper n z₀) (h : FrameOn d₁ z₀ C)
    (e : readable n x = Uncut.change C N)
    (y : readColors n x = shade n z₀)
    (c : Branched.Twin (layout τ) (shades n x)) :
    Latched d₁ (layout τ) α (evalAt n z₀.1.1.1.2) x false f := by
  obtain ⟨Y,B,H,m,o,f₁,r⟩ := b.saved
  have w : physical (forestForm H B) = Uncut.change C (mat B) := by rw [o];exact r.trans e
  have k := keyed b.tags p₀
  refine ⟨b.sites,Forest.uniform c b.sites.zone.subset b.sites.closed,b.other,b.size,
    ⟨Y,B,H,m,?_,f₁,r,?_⟩,fun i j z => h.same _ _ (k.local _ _ z)⟩
  · intro i j q
    have n₀ : ¬ α.together i j := fun t => q (f₁ i j t)
    rw [Retie.read_back m b.size f₁ w _ _ n₀] at q
    have d : currentPin n z₀ i ≠ currentPin n z₀ j := by
      intro d
      by_cases g : i ∈ α.zone
      · exact n₀ ((k _ g _).mpr d)
      rw [b.sites.zone] at g
      exact q (u.dummy t g d)
    refine ⟨(d₁.nn i j).trans (h.edge i j d q),?_⟩
    have z₀' := graded_off u.graded i j q
    change Branched.signs (readColors n x) i + Branched.signs (readColors n x) j = 0
    rw [y]
    cases o₀ : shade n z₀ i <;> cases o₁ : shade n z₀ j <;>
      simp [Branched.signs,o₀,o₁] at z₀' ⊢
  intro i j q
  have n₀ : ¬ α.together i j := fun t => q (f₁ i j t)
  rw [Retie.read_back m b.size f₁ w _ _ n₀] at q
  refine h.edge _ _ ?_ q
  intro d
  by_cases g : i ∈ α.zone
  · exact n₀ ((k _ g _).mpr d)
  rw [b.sites.zone] at g
  exact q (u.dummy t g d)

theorem strip_latched (b : Before τ z₀ x C P M) (h : Holds A w L J S (layout τ) d v l x)
    (y : FrameOn d₁ z₀ C) :
    let t := prior n z₀ x
    Holds A w L J S (layout τ) d v l t.1 ∧
      ∃ α, Latched d₁ (layout τ) α (evalAt n z₀.1.1.1.2) t.1 false t.2 := by
  have u := b.roots
  rw [b.price] at u
  obtain ⟨α,i⟩ := detach b.width b.proper u b.separate b.leaf b.side b.board
  obtain ⟨a,⟨β,m⟩,r,_,_,_⟩ := strip i h b.twin
  refine ⟨a,β,leased m u b.separate b.proper y ?_ b.side b.twin⟩
  exact r.trans (by rw [b.board,Gauge.relabel_chart])

end Logbook
end NR15.Root.High
