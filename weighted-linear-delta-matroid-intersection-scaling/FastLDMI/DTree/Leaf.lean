import FastLDMI.DTree.Feed
import FastLDMI.Tier.Route.Leaves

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

/-! # Trial at an exposed component -/

variable {i : W} {r : W → K}

def short (K : Type) [Field K] (j : W) : Answer W K := ⟨∅,Star.unitVec K j⟩

def atLeaf (x : Traverse.State V K) (B : Matrix V V K) (ρ : W → V)
    (h i : W) : Answer W K :=
  if i = h then short K h else
  ⟨pattern i h,stem i (tight (x.q ∘ ρ) (B.submatrix ρ ρ))⟩

theorem bottom_shape (p : Slice (z.stage 0) ρ h)
    (c : z.contact = Route.roots (z.stage 0)) :
    Fintype.card W = 2 ∨ z.contact.submatrix ρ ρ = 0 := by
  obtain ⟨_,_,v⟩ := z.valid 0
  obtain ⟨P,M,d⟩ := v.stored (show (z.stage 0).m (ρ h) = ρ h from p.span.mem h)
  have e (i j : W) : z.contact (ρ i) (ρ j) =
      Route.leaf ((z.stage 0).nodes (ρ h)) (ρ i) (ρ j) := by
    rw [c,Route.roots_at (x:=z.stage 0) (h:=ρ h) (p.span.mem i) (p.span.mem j)]
  cases w : (z.stage 0).nodes (ρ h) with
  | pair L J =>
    rw [w] at d
    cases d with
    | pair _ b =>
      obtain ⟨i,y⟩ := p.span.fill _ b.partner
      exact Or.inl (b.size p.span rfl y)
  | point | fork =>
    right
    ext i j
    rw [submatrix_apply,e,w]; rfl

theorem wire_bottom {A : Matrix W W K} (u : Alt A)
    (b : Fintype.card W = 2 ∨ A = 0) (n : i ≠ h) (d : r h = 0) (q : r i ≠ 0) :
    Ray h (stem i A) (slide A * graph (pattern i h) 0) ∧ r ⬝ᵥ stem i A ≠ 0 := by
  rcases b with b|b
  · have e : ({i,h} : Finset W) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp [n,b])
    refine ⟨?_,?_⟩
    · have f : pattern i h = ({i,h} : Finset W) := by
        ext j; simp only [pattern,mem_symmDiff,mem_insert,mem_singleton]; grind
      rw [f,e]; exact (horizontal_ray u b n).same (slide_all u)
    rw [dotProduct,← e,sum_pair n,d,zero_mul,add_zero,stem_cell,if_pos rfl,u.diag,
      add_zero,mul_one]
    exact q
  subst A
  rw [stem,zero_mulVec,add_zero,slide_zero,Matrix.one_mul,Star.dot_unit]
  exact ⟨Ray.unit ..,q⟩

theorem bottom (p : Slice (z.stage 0) ρ h)
    (c : z.contact = Route.roots (z.stage 0)) (σ : V ≃ Fin m)
    (s : r i ≠ 0) (a : r h ≠ 0 → i = h) :
    let b := atLeaf (z.stage 0) z.contact ρ h i
    Claim z σ (Nat.zero_le k) ρ h (r h ≠ 0) b ∧ r ⬝ᵥ b.ray ≠ 0 := by
  by_cases e : i = h
  · subst i
    rw [atLeaf,if_pos rfl]
    exact ⟨Claim.zero p σ _ (portion_zero ..) _,by change r ⬝ᵥ Star.unitVec K h ≠ 0; rwa [Star.dot_unit]⟩
  let B := z.contact.submatrix ρ ρ
  let q := (z.stage 0).q ∘ ρ
  have t : Alt B := ⟨fun _ => z.alt.diag _,fun _ _ => z.alt.skew _ _⟩
  have b : Fintype.card W = 2 ∨ tight q B = 0 := (bottom_shape p c).imp_right fun g => by
    rw [show B = 0 from g]; ext; simp [tight_apply]
  have m := tight_alt t q
  obtain ⟨j,n⟩ := wire_bottom m b e (not_ne_iff.mp (mt a e)) s
  rw [atLeaf,if_neg e]
  refine ⟨⟨⟨_,?_,j⟩,Stamp.of_pattern p i,(fun u => (e (a u)).elim),fun _ x => (Nat.not_lt_zero _ x).elim⟩,n⟩
  change Faced z σ _ ρ (pattern i h) _
  rw [Faced,pulled_zero _ _ _ p.span.inj,amount_zero]
  have v : Respects (-q) q B := fun {_ _} w => z.filtered w
  have y := (coord_layer (pattern i h) q).map (slide_preserves t v)
  rw [lead_slide] at y
  exact ⟨(slide_iso t).map (coord_plane _),y⟩

end
end FastLDMI.DTree
