import FastLDMI.TS2.Compress.Escape

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Compress

open Port
open Star (unitVec target)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {B : Matrix V V K} {f y x b : V → K} {p r h i j : V}
    {t d J R : Finset V} {s : Slots V} {w : V → ℕ}

variable {β X : Matrix V V K} {u v : Record V K} {k : V} {D E : Finset V}

structure Expanded (s : Slots V) (h : V) (R : Finset V) (w : V → ℕ)
    (B : Matrix V V K) (f : V → K) (β : Matrix V V K)
    (k : V) (u v : Record V K) : Prop where
  indices : v.indices = univ.erase k
  old : ∀ i ∈ u.indices, v.pick i = u.pick i ∧ v.vector i = u.vector i
  new : ∀ p ∉ Core s h R, ∃ J X, Top s h w B f J ∧ Tips B (room s h J) f R X ∧
    v.pick p = insert p J ∧ v.vector p = cap p R (β p) X

namespace Expanded
variable (z : Expanded s h R w B f β k u v) (a : Skeleton s h R w B f β)
    (g : Optimal s w B f (Core s h R) k u)
include z a g

theorem pair (m : i ∈ v.indices) :
    Distinct s.hub (v.pick i) ∧ ∀ y, s.Success B f (v.pick i) y ↔ y ⬝ᵥ v.vector i ≠ 0 := by
  by_cases t : i ∈ Core s h R
  · rw [z.indices] at m
    have j : i ∈ u.indices := g.indices.symm ▸ mem_erase.mpr ⟨(mem_erase.mp m).1,t⟩
    rw [(z.old i j).1,(z.old i j).2]
    exact ⟨g.valid _ j,g.exact _ j⟩
  obtain ⟨J,X,v',u',h₁,h₂⟩ := z.new i t
  rw [h₁,h₂]
  exact ⟨v'.1.attach a.toValid (off_core.mp t).1,a.repaired t v' u'⟩

theorem solve : Optimal s w B f univ k v := by
  refine ⟨mem_univ _,z.indices,fun _ _ => subset_univ _,
    fun _ m => (z.pair a g m).1,fun _ m => (z.pair a g m).2,?_⟩
  intro d _ y t
  have old (E) (h : E ⊆ Core s h R) (b : s.Success B f E y) (o : score w d ≤ score w E) :
      ∃ i ∈ v.indices, y ⬝ᵥ v.vector i ≠ 0 ∧ score w d ≤ score w (v.pick i) := by
    obtain ⟨i,m,x,r⟩ := g.best E h y b
    refine ⟨i,?_,?_⟩
    · rw [z.indices]
      rw [g.indices] at m
      exact mem_erase.mpr ⟨(mem_erase.mp m).1,mem_univ _⟩
    rw [(z.old i m).1,(z.old i m).2]
    exact ⟨x,o.trans r⟩
  by_cases e : d ⊆ Core s h R
  · exact old d e t le_rfl
  obtain ⟨p,m,l⟩ := not_subset.mp e
  obtain ⟨E,u',rfl⟩ := peel (pairProbe.mp t).1 m (off_core.mp l).1
  obtain ⟨J,X,v',_,h₁,_⟩ := z.new p l
  rcases a.escape u' l v' t with ⟨E,c,b,o⟩|⟨b,o⟩
  · exact old E c b o
  have p' : p ∈ v.indices := by
    rw [z.indices]
    exact mem_erase.mpr ⟨fun x => l (x.symm ▸ g.root),mem_univ _⟩
  rw [←h₁] at b o
  exact ⟨p,p',((z.pair a g p').2 y).mp b,o⟩
end Expanded

end Compress

end
end FastLDMI.TS2
