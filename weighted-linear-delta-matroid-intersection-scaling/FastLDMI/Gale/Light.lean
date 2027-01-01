import FastLDMI.Gale.Forward

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b w x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}

/-! A probe localized at either side of any rank-one cut suffices.
The end of the prefix may include a whole multi-arm star. -/

theorem Journey.access (l : Journey h B A.zone P (s ∪ t)) (c : Calm h B A.zone)
    (w : Bright h B A) (p : Whole h s) (d : Cross B s t a b)
    (m : t.Nonempty) (n : ∃ i ∈ s, a i ≠ 0) :
    sees h B s a A.normal ∨ ∃ X ∈ P, sees h B s a (B X.pivot) := by
  by_contra! z
  have h₁ : s ⊆ A.zone := subset_union_left.trans l.sub
  have q := c.restrict h₁ p
  let y := piece s a
  have o : A.off y := by
    by_contra e
    have u (v) (k : sees h B s v y) : sees h B s a v :=
      (k.change (f := v) (g := a) fun _ b => ⟨rfl,if_pos b⟩).flip
    rcases l.cut c p d (w.power y e) (fun _ _ b => if_neg b) with b|⟨X,k,g⟩|b
    · exact z.1 (u _ b)
    · exact z.2 X k (u _ g)
    exact (u _ b).indep 1 (by simp)
  obtain ⟨i,e,g⟩ := n
  have k : y A.pivot ≠ 0 := by
    intro h
    have v := o i (h₁ e)
    rw [h,zero_mul,show y i = a i from if_pos e] at v
    exact g v
  have zero (j) (r : j ∈ A.zone) (u : j ∉ s) : A.normal j = 0 :=
    (mul_eq_zero.mp ((o _ r).symm.trans (if_neg u))).resolve_left k
  obtain ⟨j,r⟩ := m
  have j₁ : j ∈ A.zone := l.sub (mem_union_right _ r)
  have j₂ : j ∉ s := disjoint_left.mp d.disjoint.symm r
  have x : ¬A.off (Star.unitVec K j) := fun b => by
    have h := b _ j₁
    simp [zero j j₁ j₂] at h
  have f (v) (e : sees h B s v A.normal) := e.scale q (y A.pivot)⁻¹ (g := a)
    (fun r l => by rw [←show y r = a r from if_pos l,o _ (h₁ l),inv_mul_cancel_left₀ k])
  rcases l.cut c p d (w.power _ x).flip zero with b|⟨X,t,u⟩|b
  · exact b.nonzero fun i l => unit_supp j r _ (disjoint_left.mp d.disjoint l)
  · exact z.2 X t (f _ u).flip
  exact z.1 b

theorem Journey.light (l : Journey h B A.zone P (X.zone ∪ t)) (c : Calm h B A.zone)
    (w : Bright h B A) (v : Bright h B X)
    (d : Cross B X.zone t X.normal (B X.pivot)) (m : t.Nonempty) :
    ¬X.off A.normal ∨ ∃ Y ∈ P, ¬X.off (B Y.pivot) := by
  have y := c.restrict (subset_union_left.trans l.sub) v.whole
  rcases l.access c w v.whole d m ⟨_,v.mem,by rw [v.one];exact one_ne_zero⟩ with
    z|⟨Y,p,z⟩
  · exact Or.inl ((v.iff y).mp z)
  exact Or.inr ⟨_,p,(v.iff y).mp z⟩


end
end FastLDMI.Gale
