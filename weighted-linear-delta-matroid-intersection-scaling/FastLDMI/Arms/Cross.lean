import FastLDMI.Arms.Signal

/-! # A rank-one cut in a neutral-free table -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {B : Matrix V V K}
  {s t : Finset V} {f g x y : V → K}

structure Cross (B : Matrix V V K) (s t : Finset V) (f g : V → K) : Prop where
  disjoint : Disjoint s t
  entries : ∀ i ∈ s, ∀ j ∈ t, B i j = f i * g j

omit [Fintype V] [DecidableEq V] in
theorem disjoint_zero (a : Disjoint s t) (h : Supp s x) (m : Supp t x) : x = 0 := by
  ext i
  by_cases n : i ∈ s
  · exact m i ((disjoint_left.mp a) n)
  exact h i n

omit [Fintype V] [DecidableEq V] in
theorem disjoint_coeff (a : Disjoint s t) (h : Supp s x) (m : Supp t y)
    (n : x ≠ 0) (p : y ≠ 0) {u v : K} (z : u • x + v • y = 0) :
    u = 0 ∧ v = 0 := by
  have e := eq_neg_of_add_eq_zero_left z
  have q : u • x = 0 := by
    apply disjoint_zero a
    · intro i k; simp [h _ k]
    intro i k; rw [e]; simp [m _ k]
  rw [q,zero_add] at z
  exact ⟨(smul_eq_zero.mp q).resolve_right n,(smul_eq_zero.mp z).resolve_right p⟩

omit [Fintype V] in
theorem parts_sum (a : Disjoint s t) (h : Supp (s ∪ t) x) :
    ∃ u v, Supp s u ∧ Supp t v ∧ x = u+v := by
  refine ⟨(fun i => if i ∈ s then x i else 0),(fun i => if i ∈ t then x i else 0),
    fun _ n => if_neg n,fun _ n => if_neg n,?_⟩
  ext i
  by_cases n : i ∈ s
  · simp [n,disjoint_left.mp a n]
  by_cases m : i ∈ t
  · simp [n,m]
  simp [n,m,h i (by simp [n,m])]

namespace Cross
variable (a : Cross B s t f g)
include a

omit [Fintype V] [DecidableEq V] in
theorem swap (alt : Alt B) : Cross B t s g (-f) :=
  ⟨a.disjoint.symm,fun i m j n => by rw [alt.skew,a.entries j n i m,Pi.neg_apply,mul_neg,mul_comm]⟩

omit [Fintype V] [DecidableEq V] in
theorem restrict {u v : Finset V} (m : u ⊆ s) (n : v ⊆ t) : Cross B u v f g :=
  ⟨a.disjoint.mono m n,fun i k j l => a.entries i (m k) j (n l)⟩

omit [DecidableEq V] in
theorem across (m : Supp t y) {i : V} (n : i ∈ s) :
    (B *ᵥ y) i = f i * (g ⬝ᵥ y) := by
  change B i ⬝ᵥ y = _
  rw [←smul_eq_mul,←smul_dotProduct,dotProduct_comm,dotProduct_comm _ y]
  exact support_dot m (fun j k => a.entries i n j k)

theorem right (m : flat B t g y) : Null B (s ∪ t) y := by
  refine ⟨m.1.1.mono subset_union_right,fun i n => ?_⟩
  rcases mem_union.mp n with c|c
  · change (B *ᵥ y) i = 0
    rw [a.across m.1.1 c,m.2,mul_zero]
  exact m.1.2 i c

theorem left (alt : Alt B) (m : flat B s f x) : Null B (s ∪ t) x := by
  rw [union_comm]
  exact (a.swap alt).right ⟨m.1,by rw [neg_dotProduct,m.2,neg_zero]⟩

theorem broken (p : Broken B s) (q : Broken B t) : Broken B (s ∪ t) := by
  refine ⟨p.alt,?_,?_⟩
  · rw [card_union_of_disjoint a.disjoint,Nat.add_mod,p.even,q.even]
  obtain ⟨y,m,n⟩ := q.pole g
  exact fun h => n (funext (h _ (a.right m)))

theorem right_zero (alt : Alt B) (h : Null B (s ∪ t) (x+y))
    (m : Supp s x) (n : Supp t y) (d : ∃ u, Null B s u ∧ f ⬝ᵥ u ≠ 0) :
    g ⬝ᵥ y = 0 := by
  obtain ⟨u,k,e⟩ := d
  have eq (i) (b : i ∈ s) : (B *ᵥ x) i = (-(g ⬝ᵥ y) • f + (0 : K) • g) i := by
    have z : (B *ᵥ (x+y)) i = 0 := h.2 i (mem_union_left _ b)
    rw [mulVec_add,Pi.add_apply,a.across n b] at z
    rw [eq_neg_of_add_eq_zero_left z,zero_smul,add_zero,Pi.smul_apply,smul_eq_mul,
      neg_mul,mul_comm]
  have z := functional alt k m eq
  rw [zero_mul,add_zero] at z
  exact neg_eq_zero.mp ((mul_eq_zero.mp z).resolve_right e)

theorem split (p : Broken B s) (q : Broken B t)
    (a₀ : echo B s f ≠ 0) (b₀ : echo B t g ≠ 0)
    {z : V → K} (n : Null B (s ∪ t) z) :
    ∃ c d : K, z = c • echo B s f + d • echo B t g := by
  obtain ⟨x,y,hx,hy,rfl⟩ := parts_sum a.disjoint n.1
  have gy := a.right_zero p.alt n hx hy (p.detect (fun _ => p.line a₀) (p.flat f) a₀)
  have fx : -f ⬝ᵥ x = 0 := (a.swap p.alt).right_zero p.alt
    (by rw [union_comm,add_comm];exact n) hy hx
    (q.detect (fun _ => q.line b₀) (q.flat g) b₀)
  have u : flat B s f x := by
    refine ⟨⟨hx,fun i e => ?_⟩,by simpa using fx⟩
    have v : (B *ᵥ (x+y)) i = 0 := n.2 i (mem_union_left _ e)
    rw [mulVec_add,Pi.add_apply,a.across hy e,gy,mul_zero,add_zero] at v
    exact v
  have v : flat B t g y := by
    refine ⟨⟨hy,fun i e => ?_⟩,gy⟩
    have w : (B *ᵥ (x+y)) i = 0 := n.2 i (mem_union_right _ e)
    rw [mulVec_add,Pi.add_apply,(a.swap p.alt).across hx e,fx,mul_zero,zero_add] at w
    exact w
  obtain ⟨c,rfl⟩ := p.line a₀ u
  obtain ⟨d,rfl⟩ := q.line b₀ v
  exact ⟨c,d,rfl⟩

end Cross
end FastLDMI.Arms
