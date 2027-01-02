import NR15.Root.HiStatus
import NR15.Root.HiTwin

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

variable {mp : Courier.Mix F} {xs : List (Slip F (Fin n))} {μ : Fin n → Fin n}


def Returned (a : Layout p S n) (R : Request F) :=
  ∃ b : Layout p S n, b.leg = a.leg ∧ Names b (copy R).2.1 ∧
    ∀ i ∈ Set.range a.leg, (copy R).2.2 i.val = 0

theorem returned (τ : Reprice.Task (Ordinary.Name p S) n)
    (w' : Placed ν a e (copy R).1 (copy R).2.1 (copy R).2.2)
    (h' : ∀ i : Fin n, R.2.1.1.2.1 i.val = true ↔ i.val < d) : Returned a R := by
  have e₀ := free τ ν
  subst m
  have q := order_sort (r:=R.1.size) (w:=R.1.includeAt) w'.assigned h'
  have e₁ := self q
  subst e
  have b : (layout ν).leg = a.leg := funext w'.maps.pair
  refine ⟨layout ν,b,w'.names,?_⟩
  intro i r
  rw [← b] at r
  exact (w'.mark i).trans (ite_eq_right (real_active ν r))

set_option maxHeartbeats 1400000 in
theorem respond (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (c₀ : Masks u J S) (e₀ : Tight A w L J S J S) (size : z.1.1.1.1.1 = n) :
    ∃ τ B s α, Source A w L J S l u z x v (n:=n) τ B s α ∧
      Holds A w L J S (layout τ) z.1.1.1.1.2 v l x ∧
      Returned (layout τ) (bundle n r p z v l u x) := by
  obtain ⟨m,τ,C,s,h,g,_,q⟩ := a₀.shared
  have a : m = n := h.filed.length.symm.trans size
  subst m
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans size
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (Branched.start z 0) x.2 := a₀.split
  rw [size] at t
  obtain ⟨α,a,_⟩ := h.archive k q t
  have tw : Branched.Twin (layout τ) (shades n x) := q.axes.symm ▸ q.pair
  have b : Reduced A w L J S (layout τ) z.1.1.1.1.2 v l (nowPrice n z) (initialArchive z)
      (Restart.normalized z x) := by
    rw [Restart.normalized,size]
    exact a.peeled g tw
  obtain ⟨unit,t₀,gray⟩ := colors k h.filed a₀.sparse q
  let y := transition (revision n r p v l u (Restart.normalized z x).1,(Restart.normalized z x).2)
  have loc := locates (y:=y) h.filed b.1.names c₀ e₀.sub
  have lit (j : ↥S) : y.1.1.2.1 (((layout τ).restrict e₀.sub).unit j).val = true :=
    (Restart.stable b.1 c₀ e₀ (not_unit _ _ e₀.sub j)).trans (unit _)
  have gray' (j : ↥S) : y.1.1.2.1 (injectName τ e₀.sub (.inr j,true)).val = t₀ :=
    (Restart.stable b.1 c₀ e₀ (not_gate τ _ _ ⟨j.val,e₀.sub j.property⟩)).trans (gray _)
  obtain ⟨m',ν,e',w',_⟩ := loc.place lit ⟨t₀,gray'⟩ w J

  have t (i : Fin n) : y.1.1.2.1 i.val = true ↔ i.val < z.1.1.1.1.2 := by
    have h' : y.1.1.2.1 i.val = x.1.2.1 i.val := Restart.stable b.1 c₀ e₀ (Cedar.unchanged _ _ _)
    exact (iff_of_eq (congrArg (fun v => v = true) h')).trans (Cedar.bits i h.filed q)
  obtain ⟨b',l₀,n₀,s₀⟩ := returned (R:=request r p z v u y) τ w' t
  refine ⟨τ,C,s,α,⟨h.filed,q,?_,b,
    sorted_at (R:=request r p z v u y) τ w' k.stack.root.data.bound t⟩,g,⟨b',l₀,n₀,s₀⟩⟩
  first | exact Or.inl a | exact Or.inr a

theorem office_pass (e : z.1.1.1.1.1 = n) :
    (office r p z v l u x).2 = (copy (bundle n r p z v l u x)).2 := by
  rw [office,Restart.rejoin,Restart.along]
  dsimp only
  rw [refolded_eq,sent_eq,e]
  rfl

theorem same_name {a' : Layout p T n} (l₀ : Names a v) (l₁ : Names a' v) :
    a.leg = a'.leg := by
  funext ⟨i,b⟩
  apply Fin.ext
  cases b
  · exact (l₀.tip _).symm.trans (l₁.tip _)
  exact (l₀.other _).symm.trans (l₁.other _)

theorem same_raw {τ' : Reprice.Task (Ordinary.Name p T) n}
    (h : Branched.Filed τ B π z) (e : Branched.Filed τ' C q z) : B = C := by
  obtain ⟨_,b⟩ := h.trace.physical
  obtain ⟨_,c⟩ := e.trace.physical
  exact (Twig.single b c).2

end Logbook
end NR15.Root.High
