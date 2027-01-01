import FastLDMI.Arms.Coordinates.Frame
import FastLDMI.Arms.Dag.Publish

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar Dag Scalar

variable {I V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {f r : V → K} {A : I → Site V K} {D E : Finset I} {v : V}
    {n m b : ℕ}

/-! # Transport of regularity through a compact embedding -/

variable [DecidableEq I] [Fintype I] {g : I → I} {p : I → V} {a : Finset I}

theorem Frame.reg (c : Frame h g s p) :
    Reg (mat B p) a ↔ Reg B (a.image p) := by
  constructor
  · intro k x w
    have u := c.inverse (w.1.mono (c.sub a))
    have v := k (x ∘ p) ⟨c.contract_supp w.1,fun i n => by
      change (mat B p *ᵥ (x ∘ p)) i = _
      rw [← mul_expand,u]
      exact w.2 _ (mem_image_of_mem p n)⟩
    rw [show x ∘ p = 0 from funext v] at u
    have l : x = 0 := by simpa [expand] using u.symm
    exact fun i => congrFun l i
  intro k x w i
  have v := k (expand p x) ⟨expand_supp _ w.1,fun j n => by
    obtain ⟨l,q,rfl⟩ := mem_image.mp n
    change (B *ᵥ expand p x) (p l) = _
    rw [mul_expand]
    exact w.2 l q⟩
  rw [← c.expand_eq x i,v]

variable {x y : V}

theorem regular_test (b : Broken B s) (e : y ≠ x) (a : x ∉ s) (d : y ∉ s) :
    Reg B ({x,y} ∪ s) ↔ KernelTest B s (B x) (B y) := by
  constructor
  · intro u
    rw [b.test]
    intro z k p q
    refine funext (u _ ⟨k.1.mono subset_union_right,fun i n => ?_⟩)
    rcases mem_union.mp n with m|m
    · rcases mem_insert.mp m with rfl|m
      · exact p
      rw [mem_singleton.mp m];exact q
    exact k.2 _ m
  intro u z m
  let r := piece s z
  have p : z = r + z x • Star.unitVec K x + z y • Star.unitVec K y := by
    ext i
    by_cases t : i = x
    · subst i; simp [r,piece,a,e]
    by_cases l : i = y
    · subst i; simp [r,piece,d,e]
    by_cases n : i ∈ s
    · simp [r,piece,n,t,l]
    simp [r,piece,n,t,l,m.1 i (by simp [n,t,l])]
  have rows (i) (n : i ∈ ({x,y} : Finset V) ∪ s) :
      B i ⬝ᵥ r = z x * B x i + z y * B y i := by
    have l : B i ⬝ᵥ z = 0 := m.2 i n
    rw [p,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
      Star.dot_unit,Star.dot_unit,smul_eq_mul,smul_eq_mul,b.alt.skew i x,b.alt.skew i y] at l
    linear_combination l
  have k : ∀ i ∈ s, (B *ᵥ r) i = (z x • B x + z y • B y) i :=
    fun _ n => rows _ (mem_union_right _ n)
  obtain ⟨q,w,t⟩ := b.pole (B y)
  obtain ⟨v,h,l⟩ := b.pole (B x)
  have j := functional b.alt w.1 (piece_supp _ _) k
  have i := functional b.alt h.1 (piece_supp _ _) k
  rw [w.2,mul_zero,add_zero] at j
  rw [h.2,mul_zero,zero_add] at i
  have g : z x = 0 := (mul_eq_zero.mp j).resolve_right (fun h => t (tested u _ w.1 h w.2))
  have f : z y = 0 := (mul_eq_zero.mp i).resolve_right (fun z => l (tested u _ h.1 h.2 z))
  rw [g,f,zero_smul,zero_smul,add_zero,add_zero] at p
  exact fun j => congrFun (tested u _ ⟨p.symm ▸ piece_supp _ _,fun _ n =>
    m.2 _ (mem_union_right _ n)⟩ (m.2 _ (by simp)) (m.2 _ (by simp))) j

end FastLDMI.Arms.Coordinates
