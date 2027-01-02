import NR15.Root.HiCutoff
import NR15.Root.HiLeased
import NR15.Root.HiProgress
import NR15.Root.HiScenery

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
theorem colors_from (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (h : Branched.Filed τ B π z)
    (s₀ : readColors n x = shade n (Branched.start z 0)) : Restart.Colors τ x := by
  obtain ⟨m,_,_,_,_,_,_,_,_,_,_,c⟩ := a₀.ready
  have t : m = n := c.length.symm.trans h.length
  subst m
  obtain ⟨q,b⟩ := c.stack.root.data.mono
  have a : leafBits n x = side (small n z.1.1.1.1.2) := s₀
  unfold Restart.Colors
  rw [a]
  refine ⟨fun i => ?_,q,fun i => b _ ?_⟩
  · rw [side_eq]
    exact decide_eq_true ((h.addr i) ▸ a₀.sparse.2 i)
  rw [← c.stack.root.data.input]
  exact (h.support _).mpr ⟨i,rfl⟩

variable {S₀ : Postorder.Split.Table}

set_option maxHeartbeats 1050000 in
theorem chart_move (q : Branched.Filed τ B π z)
    (h : Holds A w L J S (layout τ) d v l x)
    (f₀ : Latched d₁ (layout τ) α P x false f)
    (t : Branched.Twin (layout τ) (shades n x)) (b : Restart.Colors τ x)
    (g : Covers d₁ L S z.1.2)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    let y := transition (revision n r p v l u x,f)
    let U := copy (request r p z v u y)
    Divided U.1 S₀ → Local L T (convert (refolded U S₀)).1 := by
  intro y U d₀
  obtain ⟨q',a⟩ := f₀.change h c e
  obtain ⟨unit,t₀,gray⟩ := b
  have loc := locates (y:=y) q h.names c e.sub
  have lit (j : ↥T) : y.1.1.2.1 (((layout τ).restrict e.sub).unit j).val = true :=
    (Restart.stable h c e (not_unit _ _ e.sub j)).trans (unit _)
  have gray' (j : ↥T) : y.1.1.2.1 (injectName τ e.sub (.inr j,true)).val = t₀ :=
    (Restart.stable h c e (not_gate τ _ _ ⟨j.val,e.sub j.property⟩)).trans (gray _)
  obtain ⟨m',ν,e',w',u₀⟩ := loc.place lit ⟨t₀,gray'⟩ w K
  apply refit_place (U:=U) w' u₀ (h.next c e) a (h.twins t c e) d₀
  intro i j
  exact g i.val (e.sub i.property) j.val (e.sub j.property) _ _
    (q.addr ⟨i.val,e.sub i.property⟩) (q.addr ⟨j.val,e.sub j.property⟩)

end Logbook
end NR15.Root.High
