import Rank2.Internal.Reclass

/-! Recover the original partition after specialization. The triple
of old roots identifies the old cluster even if its representatives
were exchanged before the shifts. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent)
open Pulse (Rigid)
open Bag (Live Graph Side Cluster Rep Partition induce tie heads)
open Set
variable {m n r : ℕ} {K : Type} [Field K]
    {W Z : Cells m K} {f g h : Fin m → Fin m} {σ : Fin r → Fin m} {τ : Fin n → Fin m}
    {x y z u v k l : Fin m} {a b c i j : Fin n}
    {E E' : Fin m → Fin m → Prop}

theorem more (hp : Naji.Prime (induce E τ)) (a : Fin n) :
    ∃ i j, i ≠ a ∧ j ≠ a ∧ i ≠ j := by
  obtain ⟨i,e⟩ := hp.has a
  obtain ⟨j,hj,ha,_⟩ := hp.other i a (hp.ne e).symm
  exact ⟨i,j,(hp.ne e).symm,ha,hj.symm⟩

theorem old_dominates (q : Cluster E x y z f) (t : Rep E f τ)
    (hn : Centers E g τ) (hs : Cut.Slots (heads g) σ)
    (hp : Naji.Prime (induce E σ)) (v : Fin m) : ∃ a, g v = τ a := by
  obtain ⟨ρ,he⟩ := hn.lift hs
  have value (j) : σ (ρ j) = τ j := congrFun he j
  let a := t.at (g v)
  obtain ⟨i,j,hi,hj,ne⟩ := more (q.prime t) a
  have out (k) (hk : k ≠ a) : σ (ρ k) ∉ tie f (g v) := by
    rw [value]
    intro h
    exact hk (t.inj (h.trans (t.value _).symm))
  have hρ : ρ i ≠ ρ j := fun h => ne (t.injective
    ((value i).symm.trans ((congrArg σ h).trans (value j))))
  have hh := Bag.small_at hp (q.split (g v)) _ _ (out i hi) (out j hj) hρ
  have hv : g v ∈ heads g := hn.stable _
  rw [←hs.covers] at hv
  obtain ⟨b,-,hb⟩ := hv
  have eq : b = ρ a := hh (by show σ b ∈ tie f (g v); rw [hb]; exact rfl)
    (by show σ (ρ a) ∈ tie f (g v); rw [value]; exact t.value _)
  exact ⟨a,hb.symm.trans ((congrArg σ eq).trans (value a))⟩

theorem old_live (q : Cluster E x y z f) (t : Rep E f τ)
    (hn : Centers E g τ) (hg : Partition E g)
    (h₁ : Live E f u) (ha : g u = τ a) : f u = f (τ a) := by
  by_contra ne
  let b := t.at u
  have ab : a ≠ b := fun h => ne (((t.value u).symm.trans (congrArg (f ∘ τ) h.symm)))
  let ι := replace f τ u
  have g₁ : Rep E f ι := by
    refine ⟨?_,?_,?_⟩
    · intro i j h
      simp only [Function.comp_apply,ι,alt] at h
      exact t.inj h
    · intro i; obtain ⟨j,he⟩ := t.cover i; exact ⟨j,(alt _ j).trans he⟩
    intro i
    by_cases h : f (τ i) = f u
    · rw [show ι i = u from self h]
      exact h₁
    rw [show ι i = τ i from away h]
    exact t.ready _
  have eq : ι ⁻¹' tie g u = ({a,b} : Set (Fin n)) := by
    ext i
    simp only [mem_preimage,Bag.mem_tie,mem_insert_iff,mem_singleton_iff,ha]
    by_cases h : i = b
    · subst i
      rw [show ι b = u from self (t.value _),ha]
      simp
    have h' : f (τ i) ≠ f u := fun e => h (t.inj (e.trans (t.value _).symm))
    rw [show ι i = τ i from away h',hn.fix,or_iff_left h,t.injective.eq_iff]
  have hs := Bag.Side.restrict (hg.split u) ι
  rw [eq] at hs
  exact (q.prime g₁).no_pair ab hs

theorem old_refines (q : Cluster E x y z f) (t : Rep E f τ)
    (hn : Centers E g τ) (hg : Partition E g) (hu : g u = τ a) :
    ∀ i ∈ tie g u, ∀ j ∈ tie g u, f i = f j := by
  have hx : x ∈ tie g u → x = f (τ a) := fun e =>
    q.xmem.symm.trans (old_live q t hn hg (by rw [←q.xmem]; exact q.toPartition.live _)
      (e.trans hu))
  have hy : y ∈ tie g u → y = f (τ a) := fun e =>
    q.ymem.symm.trans (old_live q t hn hg (by rw [←q.ymem]; exact q.toPartition.live _)
      (e.trans hu))
  have hz : z ∈ tie g u → z = f (τ a) := fun e =>
    q.rmem.symm.trans (old_live q t hn hg (by rw [←q.rmem]; exact q.toPartition.live _)
      (e.trans hu))
  by_cases a : x ∈ tie g u
  · exact q.yr _ (hg.split _) (fun e => q.roots.ne ((hx a).trans (hy e).symm))
      (fun e => q.roots.graph.ne q.roots.xedge ((hx a).trans (hz e).symm))
  by_cases b : y ∈ tie g u
  · exact q.xr _ (hg.split _) a
      (fun e => q.roots.graph.ne q.roots.yedge ((hy b).trans (hz e).symm))
  exact q.xy _ (hg.split _) a b

theorem same_partition (q : Cluster E x y z f) (t : Rep E f τ)
    (hn : Centers E g τ) (hs : Cut.Slots (heads g) σ)
    (hg : Partition E g) (hp : Naji.Prime (induce E σ)) (u v) :
    g u = g v ↔ f u = f v := by
  obtain ⟨a,ha⟩ := old_dominates q t hn hs hp u
  have f₁ := old_refines q t hn hg ha
  refine ⟨fun e => f₁ u rfl v e.symm,?_⟩
  intro he
  obtain ⟨b,hb⟩ := old_dominates q t hn hs hp v
  have f₂ := old_refines q t hn hg hb
  have ax : f (τ a) = f u := f₁ _ ((hn.fix _).trans ha.symm) _ rfl
  have bx : f (τ b) = f v := f₂ _ ((hn.fix _).trans hb.symm) _ rfl
  rw [ha,hb,t.inj (show (f ∘ τ) a = (f ∘ τ) b from ax.trans (he.trans bx.symm))]

end Rank2.Internal.Sack
