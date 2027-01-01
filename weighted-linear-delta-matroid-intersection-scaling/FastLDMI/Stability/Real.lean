import FastLDMI.Stability.Assemble

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle Arbor
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V} {q : V → ℤ} {L M : Matrix V V K}
  {c : V → Bool} {τ : Twig V K} {x : Bed V K} {a : V → Twig V K} {l t : ℤ}
  {e : U → V} {k : U} {f : V → K}

theorem at_fork (m : Closed P c) (alt : Alt P.mat) (b : Branch P C h q L l f x M)
    (ch : ∀ i, C i → Arbor.Real P (region C x.m (x.m i)) (x.m i) x.q M (a (x.m i)))
    (ih : ∀ i, C i → Accurate P (region C x.m (x.m i)) (x.m i) x.q M (a (x.m i)) c) :
    Accurate P C h q L (.fork l f x a) c := by
  intro U _ _ e s k y t p n
  by_cases z : ∃ i j, Sep C c i j
  · have ht := lower_length z.choose_spec.choose_spec n
    obtain ⟨d,u⟩ := b.low.heads s
    let g := name (x.m ∘ e)
    let T := P.pieces e x.q M g
    have w (j : Names (x.m ∘ e)) : Level (T j) (d j)
        (atV g j (c ∘ e)) (t-l) (Reaches (region C x.m j.val) c (a j.val) (t-l)) := by
      have hj := b.low.name_center s j
      have h := @ih j.val hj.1
      rw [hj.2] at h
      exact h (b.low.child s j) _ (u j) _ (by omega) (smaller b.positive n _)
    apply branch_level b s y alt u w
    rcases ht.eq_or_lt with rfl|y₀
    · have v := constant_child m n b ch
      left
      refine ⟨fun r => c r.val,?_,bicolored s z v⟩
      funext j
      have q₀ : ∀ i, atV g j (c ∘ e) i = c j.val := by
        intro i
        exact (v (e i.val) (s.mem _)).trans (congrArg c (congrArg Subtype.val i.property))
      simp only [edges,sub_self,mul_zero]
      exact (plain_order (b.low.children s u j).toSafe q₀).2
    · right
      refine ⟨fun i => (w i).arrow (by omega),fun hh => ?_⟩
      obtain ⟨i,fi⟩ := child_hit s b.positive y₀ hh
      obtain ⟨j,nj⟩ := alt_name s b i
      exact ⟨i,j,(w i).ne (by omega) fi,nj⟩
  exact pure b.face z s k y t p n

theorem accurate (alt : Alt P.mat) (m : Closed P c) (v : Arbor.Real P C h q L τ) :
    Accurate P C h q L τ c := by
  induction v with
  | point b =>
    apply pure ((Arbor.Real.point b).face alt)
    rintro ⟨i,j,u,w,n⟩
    have r := depth_positive (q := fun _ => 0) (.point b) m (show Sep _ c i j from ⟨u,w,n⟩)
    simp [depth] at r
  | pair b =>
    apply pure (b.face alt)
    rintro ⟨i,j,u,w,n⟩
    have r := depth_positive (.pair b) m (show Sep _ c i j from ⟨u,w,n⟩)
    simp [depth] at r
  | fork b ch ih => exact at_fork m alt b ch ih

end
end FastLDMI.Stability
