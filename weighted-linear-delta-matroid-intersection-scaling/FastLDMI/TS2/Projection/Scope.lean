import FastLDMI.TS2.Chip.Limit
import FastLDMI.TS2.Recursive.Request

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Projection

open Compress Port
variable {V U K : Type} [DecidableEq V] [DecidableEq U] [Field K] [Fintype V] [Fintype U]
    {s : Slots V} {t : Slots U} {g : U → U} {e : U → V} {π : V → U}
    {B β : Matrix V V K} {A : Matrix U U K} {f y x : V → K} {r : U → K}
    {D R J : Finset V} {d b : Finset U} {w : V → ℕ} {p i j h : V} {k l : U}

structure Scope (e : U → V) (s : Slots V) (t : Slots U) (D : Finset V) : Prop where
  inj : Function.Injective e
  image : univ.image e = D
  hub : ∀ i, e (t.hub i) = s.hub (e i)
  all : t.usable = univ

theorem probes_image (e : U → V) (d : Finset U) :
    ((univ : Finset Bool).disjSum d).image (Sum.map id e) = univ.disjSum (d.image e) := by
  ext (i|i) <;> simp [Sum.exists]

theorem kernel (b : Function.Injective e) (B : Matrix V V K) (f y : V → K)
    (d : Finset U) :
    KernelTest (B.submatrix e e) d (f ∘ e) (y ∘ e) ↔ KernelTest B (d.image e) f y := by
  rw [←probes_reg,←probes_reg,←probes_image]
  symm
  apply reg_image (Sum.map_injective.mpr ⟨Function.injective_id,b⟩)
  rintro ((_ | _) | i) ht ((_ | _) | j) hs <;> rfl

theorem disj_image (e : U → V) (d : Finset U) :
    (d.disjSum d).image (Sum.map e e) = (d.image e).disjSum (d.image e) := by
  ext (i|i) <;> simp [Sum.exists]

namespace Scope
variable (z : Scope e s t D)
include z

theorem pointer (i : U ⊕ U) : e (Star.pointer t.hub i) = Star.pointer s.hub (Sum.map e e i) := by
  cases i
  · exact z.hub _
  rfl

theorem pair (B : Matrix V V K) (d : Finset U) :
    Reg (t.pair (B.submatrix e e)) (d.disjSum d) ↔
      Reg (s.pair B) ((d.image e).disjSum (d.image e)) := by
  rw [←disj_image]
  symm
  apply reg_image (Sum.map_injective.mpr ⟨z.inj,z.inj⟩)
  intro i _ j _
  simp only [Slots.pair,submatrix_apply,z.pointer]

theorem success (B : Matrix V V K) (f y : V → K) (d : Finset U) :
    t.Success (B.submatrix e e) (f ∘ e) d (y ∘ e) ↔ s.Success B f (d.image e) y := by
  have m : t.pair (B.submatrix e e) = (s.pair B).submatrix (Sum.map e e) (Sum.map e e) := by
    ext i j
    simp only [Slots.pair,submatrix_apply,z.pointer]
  have q (f : V → K) : (f ∘ e) ∘ Star.pointer t.hub =
      (f ∘ Star.pointer s.hub) ∘ Sum.map e e := by funext i;simp [z.pointer]
  rw [Slots.Success,Slots.Success,m,q,q,kernel (Sum.map_injective.mpr ⟨z.inj,z.inj⟩),disj_image]

theorem distinct : Distinct t.hub d ↔ Distinct s.hub (d.image e) := by
  rw [distinct_iff,distinct_iff]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro i n j m u
      obtain ⟨k,v,rfl⟩ := mem_image.mp n
      obtain ⟨l,w,rfl⟩ := mem_image.mp m
      rw [←z.hub,←z.hub] at u
      exact congrArg e (a v w (z.inj u))
    intro i m t
    obtain ⟨k,v,rfl⟩ := mem_image.mp m
    obtain ⟨l,u,r⟩ := mem_image.mp t
    exact b k v (z.inj (r.trans (z.hub _).symm) ▸ u)
  rintro ⟨a,b⟩
  constructor
  · intro i m j n h
    exact z.inj (a (mem_image_of_mem e m) (mem_image_of_mem e n)
      (by rw [←z.hub,←z.hub,h]))
  exact fun i u v => b _ (mem_image_of_mem e u) (mem_image.mpr ⟨_,v,z.hub i⟩)

end Scope

end Projection

end
end FastLDMI.TS2
