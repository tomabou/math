import NR15.Root.HiPlaced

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

def bundle (n r p : ℕ) (z : Depot F) (v : Addr) (l u : Ordinary.Answer) (x : Tableau F) :=
  request r p z v u (transition (revision n r p v l u (Restart.normalized z x).1,
      (Restart.normalized z x).2))

structure Source (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (l u : Ordinary.Answer) (z : Depot F) (x : Tableau F) (v : Addr)
    (τ : Reprice.Task (Ordinary.Name p S) n) (B : Matrix (Fin n) (Fin n) F)
    (s : Fin n → ℤ) (α : Spin.Structure (Fin n)) : Prop where
  filed : Branched.Filed τ B s z
  sync : InSync (layout τ) B s x
  arc : Archived (layout τ) α (nowPrice n z) x true (initialArchive z) ∨
    Archived (layout τ) α (nowPrice n z) x false (initialArchive z)
  reduce : Reduced A w L J S (layout τ) z.1.1.1.1.2 v l (nowPrice n z) (initialArchive z)
    (Restart.normalized z x)
  align : SortedAt n z.1.1.1.1.2 (bundle n r p z v l u x)

set_option maxHeartbeats 1400000 in
theorem source (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (c₀ : Masks u J S) (e₀ : Tight A w L J S J S) (size : z.1.1.1.1.1 = n) :
    ∃ τ B s α, Source A w L J S l u z x v (n:=n) τ B s α := by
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
  refine ⟨τ,C,s,α,h.filed,q,?_,b,
    sorted_at (R:=request r p z v u y) τ w' k.stack.root.data.bound ?_⟩
  · first | exact Or.inl a | exact Or.inr a
  intro i
  have h' : y.1.1.2.1 i.val = x.1.2.1 i.val := Restart.stable b.1 c₀ e₀ (Cedar.unchanged _ _ _)
  exact (iff_of_eq (congrArg (fun v => v = true) h')).trans (Cedar.bits i h.filed q)

end Logbook
end NR15.Root.High
