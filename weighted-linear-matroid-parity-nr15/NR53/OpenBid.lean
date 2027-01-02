import NR53.OpenKept
import NR53.Jump

/-! The raw parent outputs at the instant of opening have the
same prices as the child products. Their tight outputs now span
the whole released family, including non-star products. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {a : I → G} {A B : Form F (I → F)} {c d z : I → F}
  {x y : Ext F (I → F)}
variable {U V : Type} {D : Family F I U} {R : Hubs D H}
  {C : Family F I V} {S : Hubs C G} {f : H → G}

section
open Skew.Hubs
namespace SplitForm
variable {p s : I → ℤ} {P : H → FamilyOut F I}

def action (q : SplitForm a A B) : Ext F (I → F) →ₗ[F] Ext F (I → F) :=
  (push q.lift).toLinearMap.comp q.localForm.C

structure Exact (p s : I → ℤ) (q : SplitForm S.ofAxis A B) (l : Opening R S) : Prop where
  contact : Compatible p s q.localForm l.localForm
  price : ∀ i, Exposure p s (p i) (s i) (gen F (q.lift (axis F i))) (gen F (l.lift (axis F i)))

def emit (q : SplitForm S.ofAxis A B) (l : Opening R S)
    (P : H → FamilyOut F I) (f : H → G) (b : G) :=
  transfer (grouped P f b) q.action l.action

variable {q : SplitForm S.ofAxis A B} {l : Opening R S} (v : Exact p s q l)
  (r : Shape R p s P)
include v r

theorem realized (f : H → G) (b : G) :
    Realizes p s (emit q l P f b) (Opening.pieces l f b) := by
  refine ⟨⟨_,_,.empty _,q.separates.one,l.separates.one⟩,?_,?_⟩
  · rintro w d _ _ ⟨x,y,m,rfl,rfl⟩
    obtain ⟨h,e⟩ := Join.bound m (fun k _ => r.real k)
    exact ⟨(h.contract v.contact).transport v.price,e⟩
  · rw [emit,transfer_set,← Submodule.map_span,grouped,join_span,swap_parts (B := virtuals R) (fun k _ => (r.real k).span),blends,Submodule.map_span]
    rfl

omit v in
theorem charged [Finite G] (par : ∀ i, f (R.ofAxis i) = S.ofAxis i)
    (o : ∀ i, s i % 2 = 1) (c z : I → F) :
    Costs (Join (emit q l P f) Set.univ) B c z =
      Costs (Join P Set.univ) A (q.adj c) (q.adj z) := by
  apply q.fees (f := f) c z _ (r.central o)
  · intro b w x
    constructor
    · rintro ⟨d,y,t,u,h,e,_⟩; exact ⟨t,⟨d,u,h⟩,e⟩
    · rintro ⟨t,⟨d,u,h⟩,e⟩; exact ⟨d,_,t,u,h,e,rfl⟩
  · intro b w d x y h
    exact (r.place b h).more (fun i e => (par i).symm.trans (congrArg f e))

end SplitForm
end

/-! A price-compatible shear and its action on *all* trial rows.
The price of a minimum nonzero coordinate cannot change. -/
section
variable {p s : I → ℤ} {u r : ℤ} {k : I → I} {b : I → F}
  {L M : (I → F) →ₗ[F] (I → F)}

structure Shear (p s : I → ℤ) (k : I → I) (b : I → F)
    (L : (I → F) →ₗ[F] (I → F)) : Prop where
  entry : ∀ i, L (axis F i) = axis F i + b i • axis F (k i)
  pinned : ∀ i, b (k i) = 0
  same : ∀ i, b i ≠ 0 → p (k i) ≤ p i ∧ s (k i) = s i

namespace Shear
variable (h : Shear p s k b L)
include h

omit [Fintype I] in
theorem expose (m : ∀ i, M (axis F i) =
    axis F i + (if p (k i) = p i then b i else 0) • axis F (k i)) (i : I) :
    Exposure p s (p i) (s i) (gen F (L (axis F i))) (gen F (M (axis F i))) := by
  rw [h.entry,m,map_add,map_add,map_smul,map_smul]
  refine (Exposure.atom _ _ _).add ?_
  by_cases w : b i = 0
  · simp only [w,ite_self,zero_smul]
    exact .zero
  obtain ⟨e,v⟩ := h.same _ w
  rcases e.eq_or_lt with l|l
  · rw [ite_eq_left l]
    exact ((Exposure.atom p s _).change l v).scale _
  · rw [ite_eq_right l.ne,zero_smul]
    exact (((Exposure.atom p s _).change rfl v).scale _).up l

theorem quote (m : Bid p u z r) :
    Bid p u (fun i => z ⬝ᵥ L (axis F i)) r := by
  have e (i : I) : z ⬝ᵥ L (axis F i) = z i + b i * z (k i) := by
    rw [h.entry,dotProduct_add,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul]
  have f (i : I) : z ⬝ᵥ L (axis F (k i)) = z (k i) := by simp [e,h.pinned]
  constructor
  · intro i v
    dsimp only at v
    rw [e] at v
    by_cases n : z i = 0
    · rw [n,zero_add] at v
      obtain ⟨j,g⟩ := mul_ne_zero_iff.mp v
      have := (h.same _ j).1
      have := m.1 _ g
      omega
    exact m.1 i n
  · obtain ⟨i,v,w⟩ := m.2
    by_cases n : z ⬝ᵥ L (axis F i) = 0
    · rw [e] at n
      have l : b i * z (k i) ≠ 0 := by intro a; rw [a,add_zero] at n; contradiction
      obtain ⟨j,g⟩ := mul_ne_zero_iff.mp l
      have := (h.same _ j).1
      have := m.1 _ g
      exact ⟨k i,by simpa only [f] using g,by omega⟩
    · exact ⟨i,n,w⟩

end Shear

end

end NR53.Wedge
