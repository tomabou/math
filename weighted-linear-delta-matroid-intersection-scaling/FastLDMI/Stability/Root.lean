import FastLDMI.Stability.Real

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle Arbor
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V} {q : V → ℤ} {L M : Matrix V V K}
  {c : V → Bool} {τ : Twig V K} {x : Bed V K} {a : V → Twig V K} {l t : ℤ}
  {e : U → V} {k : U} {f : V → K}

variable {X : Store V K}

def Bound (C : V → Prop) (c : V → Bool) (X : Store V K) (t : ℤ) :=
  ∀ i j, Sep C c i j → joint X i j ≤ t

def Attain (C : V → Prop) (c : V → Bool) (X : Store V K) (t : ℤ) :=
  ∃ i j, Sep C c i j ∧ joint X i j = t

omit [Fintype V] [Field K] in
theorem small (p : Bound C c X t) (h : V) :
    Small (region C X.m h) c (X.nodes h) t := by
  rintro i j ⟨⟨u,d⟩,⟨v,k⟩,n⟩
  have b := p i j ⟨u,v,n⟩
  rwa [joint,d,k,if_pos rfl] at b

omit [Fintype V] [Field K] [DecidableEq U] in
theorem hit (s : Span C e) (w : Attain C c X t) (p : 0 < t) :
    ∃ r : Names (X.m ∘ e), Reaches (region C X.m r.val) c (X.nodes r.val) t := by
  obtain ⟨i,j,⟨u,v,n⟩,h⟩ := w
  rw [joint] at h
  split at h
  · rename_i d
    obtain ⟨i,rfl⟩ := s.fill i u
    exact ⟨name (X.m ∘ e) i,e i,j,⟨⟨u,rfl⟩,⟨v,d.symm⟩,n⟩,h⟩
  omega

theorem carry_ne {R N : Change V K} (r : Iso R) (n : N ≠ 0) : carry R N ≠ 0 := by
  intro f
  have k := congrArg (fun A => R⁻¹ * A * R) f
  simp only [carry,← Matrix.mul_assoc,nonsing_inv_mul _ r.unit,Matrix.one_mul,
    Matrix.mul_zero,Matrix.zero_mul] at k
  rw [Matrix.mul_assoc,nonsing_inv_mul _ r.unit,Matrix.mul_one] at k
  exact n k

theorem root (v : Forest P C X L) (alt : Alt P.mat) (m : Closed P c) (s : Span C e)
    (p : 0 ≤ t) (b : Bound C c X t) :
    Fits (X.q ∘ e) (2*t) (project (P.tile e X.q L) (c ∘ e)) ∧
    (0 < t → Attain C c X t → front (X.q ∘ e) (2*t) (project (P.tile e X.q L) (c ∘ e)) ≠ 0) := by
  obtain ⟨d,u⟩ := v.heads s
  let g := name (X.m ∘ e)
  let T := P.pieces e X.q L g
  have w (j : Names (X.m ∘ e)) : Level (T j) (d j)
      (atV g j (c ∘ e)) t (Reaches (region C X.m j.val) c (X.nodes j.val) t) := by
    have hj := v.name_center s j
    have y := v.stored j.val hj.1
    rw [hj.2] at y
    exact accurate alt m y (v.child s j) _ (u j) _ p (small b j.val)
  obtain ⟨f,z⟩ := order_join (T := T) (c := c ∘ e) (fun j => (v.children s u j).toSafe)
    (fun j => (w j).fits)
  rw [Input.join_price] at f z
  have fil := slide_preserves (v.skew s alt) (v.allowed s)
  rw [← v.weave s,project_act]
  refine ⟨f.transport fil,fun y a => ?_⟩
  change front _ _ (carry _ (project (Table.join g T) (c ∘ e))) ≠ 0
  rw [f.leading fil,z]
  apply carry_ne fil.leading.toIso
  obtain ⟨j,k⟩ := hit s a y
  intro ne
  apply (w j).ne y k
  ext r l
  exact (weave_at g (edges T (c ∘ e) (2*t)) j r l).symm.trans
    (congrArg (fun A : Change U K => A (here g j r) (here g j l)) ne)

end
end FastLDMI.Stability
