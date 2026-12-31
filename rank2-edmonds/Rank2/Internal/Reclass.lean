import Rank2.Internal.CordTravel

/-! When an induced prime graph is present, all its vertices are live
in distinct new classes. Select them first, then vertices with an old
crossing edge in the remaining classes. -/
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

theorem away_three (p : Fin n → Fin m) (x y z : Fin m) (g : Fin m → Fin m)
    (hx : g x = x) (hy : g y = y) (hz : g z = z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pa : p a = x) (pb : p b = y) (pc : p c = z) (u : Fin m) :
    ∃ i j, p i ∉ tie g u ∧ p j ∉ tie g u ∧ i ≠ j := by
  by_cases h : g u = x
  · exact ⟨b,c,by simp [pb,h,hy,xy.symm],by simp [pc,h,hz,xz.symm],
      fun e => yz (pb.symm.trans ((congrArg p e).trans pc))⟩
  by_cases t : g u = y
  · exact ⟨a,c,by simp [pa,hx,t,xy],by simp [pc,hz,t,yz.symm],
      fun e => xz (pa.symm.trans ((congrArg p e).trans pc))⟩
  exact ⟨a,b,by simp [pa,hx,Ne.symm h],by simp [pb,hy,Ne.symm t],
    fun e => xy (pa.symm.trans ((congrArg p e).trans pb))⟩

theorem separate (q : Cluster E (τ a) (τ b) (τ c) h) (hp : Naji.Prime (induce E τ)) :
    Function.Injective (h ∘ τ) := by
  intro i j e
  obtain ⟨d,t,hd,ht,ne⟩ := away_three τ _ _ _ h q.xmem q.ymem q.rmem q.roots.ne
    (q.roots.graph.ne q.roots.xedge) (q.roots.graph.ne q.roots.yedge)
    (a := a) (b := b) (c := c) rfl rfl rfl (τ j)
  exact Bag.small_at hp (q.split _) d t hd ht ne e rfl

theorem live_old (hi : Function.Injective (h ∘ τ)) (hp : Naji.Prime (induce E τ))
    (i : Fin n) : Live E h (τ i) := by
  obtain ⟨j,e⟩ := hp.has i
  exact ⟨τ j,fun e' => hp.ne e (hi e').symm,e⟩

theorem old_exit (hg : Graph E) (hi : Function.Injective (h ∘ τ))
    (hp : Naji.Prime (induce E τ)) (x : Fin m) :
    ∃ i, h i = h x ∧ Live E h i := by
  let a : Fin n := ⟨0,by
    have h := hp.large; simp at h; omega⟩
  obtain ⟨b,e⟩ := hp.has a
  have hn : (tie h x)ᶜ.Nonempty := by
    by_cases h₁ : h (τ b) = h x
    · exact ⟨τ a,fun g => hp.ne e (hi (g.trans h₁.symm))⟩
    exact ⟨τ b,h₁⟩
  obtain ⟨i,e',j,ne,ij⟩ := hg.meet (tie h x) ⟨x,rfl⟩ hn
  exact ⟨i,e',j,fun g => ne (g.trans e'),ij⟩

structure Reset (E : Fin m → Fin m → Prop) (h f : Fin m → Fin m) (τ : Fin n → Fin m) : Prop where
  same : ∀ i, h (f (h i)) = h i
  exit : ∀ i, Live E h (f (h i))
  fix : ∀ i, f (h (τ i)) = τ i

structure Centers (E : Fin m → Fin m → Prop) (g : Fin m → Fin m) (τ : Fin n → Fin m) : Prop where
  stable : ∀ i, g (g i) = g i
  exit : ∀ i, Live E g (g i)
  fix : ∀ i, g (τ i) = τ i

namespace Reset
variable (d : Reset E h f τ)
include d

theorem eq (i j : Fin m) : (f ∘ h) i = (f ∘ h) j ↔ h i = h j :=
  ⟨fun a => (d.same i).symm.trans ((congrArg h a).trans (d.same j)),congrArg f⟩

theorem centers : Centers E (f ∘ h) τ :=
  ⟨fun i => congrArg f (d.same i),fun i => by
    obtain ⟨j,ne,e⟩ := d.exit i
    exact ⟨j,mt (d.eq _ _).mp ne,e⟩,d.fix⟩

theorem frame (e : ∀ i j, E i j → Edge Z i j)
    (hc : Cluster (Edge Z) x y z h) (hs : Cut.Slots (heads (f ∘ h)) σ) :
    Frame Z (f ∘ h) σ := by
  have hg : Graph (Edge Z) := hc.roots.graph
  have hp : Partition (Edge Z) (f ∘ h) := by
    refine ⟨d.centers.stable,?_,?_⟩
    · intro i; rw [show tie (f ∘ h) i = tie h i by ext j; exact d.eq j i]
      exact hc.split _
    intro i
    obtain ⟨j,ne,he⟩ := d.centers.exit i
    exact ⟨j,by rwa [d.centers.stable] at ne,e _ _ he⟩
  have q := hp.rep hs.inj hs.covers
  refine ⟨hg,hp,hs,hc.prime ?_⟩
  refine ⟨fun _ _ z => q.inj ((d.eq _ _).mpr z),?_,?_⟩
  · intro x; obtain ⟨i,he⟩ := q.cover x; exact ⟨i,(d.eq _ _).mp he⟩
  intro i
  obtain ⟨j,ne,he⟩ := q.ready i
  exact ⟨j,mt (d.eq _ _).mpr ne,he⟩

end Reset

theorem Centers.lift (q : Centers E g τ) (hs : Cut.Slots (heads g) σ) :
    ∃ ρ : Fin n → Fin r, σ ∘ ρ = τ := by
  have all (i) : ∃ j, σ j = τ i := by
    have : τ i ∈ heads g := q.fix i
    rw [←hs.covers] at this
    obtain ⟨j,-,he⟩ := this
    exact ⟨j,he⟩
  choose ρ hρ using all
  exact ⟨ρ,funext hρ⟩

end Rank2.Internal.Sack
