import NR15.Tier.Odd

/-! The unique trial completion in O1. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Matrix Set Sum NR53.Skew

variable {F I : Type} [Field F] [Fintype I]

theorem exists_response {M : Type} [AddCommGroup M] [Module F M] (Z : M → Prop) :
    ∃ x, Response F Z x := by
  by_cases ex : ∃ x, Line F Z x
  · obtain ⟨x,h⟩ := ex
    exact ⟨x,fun _ => h,fun _ _ => h.ne⟩
  · exact ⟨0,fun n => False.elim (n rfl),fun y hy => False.elim (ex ⟨y,hy⟩)⟩

theorem Response.head {A : Matrix I I F} {c : I → F} {v : Option I → F}
    (h : Response F (nullspace (border A c)) v) (a : Alt A) :
    v none ≠ 0 ↔ Regular A := by
  constructor
  · intro n
    by_contra s
    have vn : v ≠ 0 := fun e => n (congrFun e none)
    obtain ⟨t,x,rfl⟩ := NR53.Skew.split v
    exact n (singular_head a s (line_iff.mp (h.line vn)))
  · intro r
    obtain ⟨u,hu⟩ := r.surj c
    have l := r.border_line a hu
    have n := h.nonzero _ (line_iff.mpr l)
    obtain ⟨t, ht⟩ := (h.line n).gen _ l.kill
    intro e
    have q : (1 : F) = t * v none := congrFun ht none
    rw [e, mul_zero] at q
    exact one_ne_zero q

omit [Fintype I] in
theorem gather_head [DecidableEq I] {J : Type} [Fintype J] (leg : J → I) (v : Option J → F) :
    gather F (Option.map leg) v none = v none := by
  rw [gather_at, Fintype.sum_option]
  simp

namespace Ordinary
variable {B W Y : Type} [Fintype B] [Fintype W] [Fintype Y]
  [DecidableEq B] [DecidableEq W] {w : Bool} {K : Matrix B W F}
  {f : B ⊕ W → F} {U : Set B} {q : Prop} {leg : Y → B ⊕ W}
  [Fintype (Sel U q Y)] {z : Rows B ⊕ Sel U q Y → F}

theorem trial_read (allowed : q → w = true) (mono : MonoTrial w f)
    (h : Response F (nullspace (ordinary w K f U q leg)) z) :
    readOdd F w U q leg z none ≠ 0 ↔
      Valid U q leg w ∧ Regular ((bipartite K).submatrix leg leg) := by
  by_cases good : Valid U q leg w
  · obtain ⟨v,g⟩ := exists_response (F := F)
      (nullspace (border ((bipartite K).submatrix leg leg) (f ∘ leg)))
    obtain ⟨t, tn, ht⟩ := reduction allowed good mono h g
    have a : Alt ((bipartite K).submatrix leg leg) := by
      let D := Matrix.of fun (i : B ⊕ W) (j : Y) => (Pi.single (leg j) 1 : B ⊕ W → F) i
      have e : Dᵀ * bipartite K * D = (bipartite K).submatrix leg leg := by
        ext i j
        have eq : Dᵀ i = (Pi.single (leg i) 1 : B ⊕ W → F) := rfl
        rw [Matrix.mul_apply]
        simp [Matrix.mul_apply, D, Pi.single_apply]
      rw [← e]
      exact Alt.congruence (bipartite_alt K) D
    rw [ht, Pi.smul_apply, smul_eq_mul, gather_head, ← g.head a]
    simp [tn, good]
  · rw [invalid good h]
    simp [good]

theorem unique_trial (allowed : q → w = true) (mono : MonoTrial w f)
    (h : Response F (nullspace (ordinary w K f U q leg)) z)
    (noNeutral : Function.Injective leg → Nonempty Y →
      ¬Regular ((bipartite K).submatrix leg leg)) :
    readOdd F w U q leg z none ≠ 0 ↔ IsEmpty Y ∧ U = univ ∧ (q ↔ w = true) := by
  rw [trial_read allowed mono h, valid_iff allowed]
  constructor
  · rintro ⟨⟨inj,rfl,e⟩, r⟩
    have empty : IsEmpty Y := ⟨fun y => noNeutral inj ⟨y⟩ r⟩
    exact ⟨empty, by ext b; simp [unused, Set.mem_range], e⟩
  · rintro ⟨empty,rfl,e⟩
    exact ⟨⟨fun y => isEmptyElim y, by ext b; simp [unused, Set.mem_range], e⟩,
      fun x _ => funext (fun y => isEmptyElim y)⟩

end Ordinary
end NR15.Tier
