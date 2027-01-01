import FastLDMI.DTree.Warp

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

/-! # Piecewise partitions and the old row -/

def down (s : Traverse.Entry V K) (ρ : W → V) := name (s.item.low.m ∘ ρ)

def below (ρ : W → V) (G : W → I) (i : I) : Part G i → V :=
  fun j => ρ j.val

structure Slice (y : Traverse.State V K) (ρ : W → V) (h : W) : Prop where
  span : Span (y.part (ρ h)) ρ

namespace Slice
variable (p : Slice y ρ h) (u : Route.Step policy x s y)
include p u

omit [Fintype W] [DecidableEq W] in
theorem exposed (d : ρ h = s.item.hub) : ∃ o, Warp s ρ o h := by
  have t (i : V) : y.part (ρ h) i ↔ i ∈ s.item.scope := by rw [d]; exact (u.scope i).symm
  obtain ⟨o,r⟩ := p.span.fill s.origin ((t _).mpr u.good.origin)
  exact ⟨o,⟨p.span.inj,fun i => (t _).mp (p.span.mem i),
    fun i b => p.span.fill i ((t _).mpr b)⟩,r,d⟩

omit [Fintype W] [DecidableEq W] in
theorem away (d : ρ h ≠ s.item.hub) (i : W) : ρ i ∉ s.item.scope :=
  fun q => d ((show y.m (ρ i) = ρ h from p.span.mem i).symm.trans ((u.scope _).mp q))

omit [Fintype W] [DecidableEq W] in
theorem skip (d : ρ h ≠ s.item.hub) : Slice x ρ h := by
  have a (i : W) : x.m (ρ i) = ρ h := (u.outside (p.away u d i)).1.trans (p.span.mem i)
  refine ⟨⟨p.span.inj,a,fun i b => p.span.fill i ?_⟩⟩
  exact (u.finer (b.trans (a h).symm)).trans (p.span.mem h)

end Slice

namespace Warp
variable (w : Warp s ρ o h) (u : Route.Step policy x s y)
include w u

omit [Fintype W] [DecidableEq W] in
theorem old :
    ∃ P₀ A N q l f, Tier.Branch P₀ (y.part s.item.hub) s.origin q A l f s.item.low N ∧
      s.item.row ∘ ρ = f ∘ ρ := by
  have a := w.outer u
  cases u with
  | openAt p =>
    obtain ⟨P,A,N,q,l,b,_⟩ := p.old
    exact ⟨P,A,N,q,l,_,b,funext fun i => if_pos (a.mem i)⟩

omit [Fintype W] [DecidableEq W] in
theorem ready : Polar.Ready (s.item.low.q ∘ ρ) o (s.item.row ∘ ρ) := by
  obtain ⟨_,_,_,_,_,_,b,z⟩ := w.old u
  rw [z]; exact b.row (w.outer u) w.first

theorem force {a : Heads (down s ρ)} (b : ∀ j, ρ (a j).val = j.val) :
    Power (Port.hub a) (tight (s.item.low.q ∘ ρ) (s.item.low.B.submatrix ρ ρ)) o
      (exactRow (s.item.low.q ∘ ρ) o (s.item.row ∘ ρ)) := by
  obtain ⟨_,_,_,_,_,_,d,z⟩ := w.old u
  rw [z]
  exact branch_force d (w.outer u) w.first b

omit [Fintype W] [DecidableEq W] in
theorem alt : Alt (s.item.low.B.submatrix ρ ρ) :=
  ⟨fun i => u.good.diag _ (w.span.mem i), fun i j =>
    u.good.skew _ (w.span.mem i) _ (w.span.mem j)⟩

omit [Fintype W] [DecidableEq W] in
theorem allowed :
    Respects (-(s.item.low.q ∘ ρ)) (s.item.low.q ∘ ρ) (s.item.low.B.submatrix ρ ρ) := by
  obtain ⟨_,_,_,_,_,_,d,_⟩ := w.old u
  exact d.low.allowed (w.outer u)

omit [DecidableEq W] in
theorem child {a : Heads (down s ρ)} (b : ∀ j, ρ (a j).val = j.val)
    (i : Names (s.item.low.m ∘ ρ)) :
    Slice x (below ρ (down s ρ) i) (a i) := by
  have m (j : Part (down s ρ) i) : x.m (ρ j.val) = i.val :=
    (u.inside (w.span.mem j.val)).1.trans (congrArg Subtype.val j.property)
  constructor
  change Span (x.part (ρ (a i).val)) _
  rw [b]
  refine ⟨w.span.inj.comp Subtype.val_injective,m,?_⟩
  intro j p
  have n : j ∈ s.item.scope := (u.closed ((show x.m j = _ from p).trans
    (m (a i)).symm)).mpr (w.span.mem _)
  obtain ⟨j,rfl⟩ := w.span.fill j n
  exact ⟨⟨j,Subtype.ext ((u.inside n).1.symm.trans p)⟩,rfl⟩

omit [DecidableEq W] in
theorem branching : ∃ i j, down s ρ i ≠ down s ρ j := by
  obtain ⟨_,_,_,_,_,_,d,_⟩ := w.old u
  obtain ⟨i,p,m⟩ := d.split
  obtain ⟨j,rfl⟩ := (w.outer u).fill _ p
  exact ⟨j,o,by simp [down,w.first,m]⟩

end Warp

end
end FastLDMI.DTree
