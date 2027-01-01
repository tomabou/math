import FastLDMI.Stability.Local

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle Arbor
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V} {q : V → ℤ} {L M : Matrix V V K}
  {c : V → Bool} {τ : Twig V K} {x : Bed V K} {a : V → Twig V K} {l t : ℤ}
  {e : U → V} {k : U} {f : V → K}

def Accurate (P : Input V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (τ : Twig V K) (c : V → Bool) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    ∀ k, e k = h → ∀ t, 0 ≤ t → Small C c τ t →
      Level (P.tile e q L) k (c ∘ e) t (Reaches C c τ t)

theorem pure (u : Face P C h q L) (d : ¬∃ i j, Sep C c i j) :
    Accurate P C h q L τ c := by
  intro U _ _ e s k y t p _
  apply basic _ (u.good s k y).toSafe (b := c h) _ p
  · rintro _ ⟨i,j,w,_⟩; exact d ⟨_,_,w⟩
  intro i
  by_contra n; exact d ⟨_,_,s.mem i,u.center,n⟩

theorem branch_level (b : Branch P C h q L l f x M) (s : Span C e) (y : e k = h)
    (alt : Alt P.mat)
    {d : Heads (name (x.m ∘ e))} (z : ∀ j, e (d j).val = j.val)
    (w : ∀ j, Level (P.pieces e x.q M (name (x.m ∘ e)) j) (d j)
      (atV (name (x.m ∘ e)) j (c ∘ e)) (t-l)
      (Reaches (region C x.m j.val) c (a j.val) (t-l)))
    (o : Opens d (edges (P.pieces e x.q M (name (x.m ∘ e))) (c ∘ e) (2*(t-l)))
      (Reaches C c (.fork l f x a) t)) :
    Level (P.tile e q L) k (c ∘ e) t (Reaches C c (.fork l f x a) t) := by
  let g := name (x.m ∘ e)
  let T := P.pieces e x.q M g
  let R := fuse k (f ∘ e) (x.B.submatrix e e)
  have m : Preserves (Table.join g T).q (Table.join g T).q R := by
    rw [Input.join_price]
    exact fuse_price (b.row s y) (b.low.skew s alt) (b.low.allowed s)
  have j : ((Table.join g T).act R).rise k l = P.tile e q L := by
    rw [← b.rise s y,← b.lower s y,← b.low.weave s]
    simp only [R,T,g,Table.act,fuse,Matrix.mul_assoc]
  have good : (((Table.join g T).act R).rise k l).Good k := by rw [j]; exact b.top s k y
  have r := level_join (b.low.children s z) (fuse_count (b.row s y).unit (b.low.skew s alt)) m
    b.positive good (fun i => (w i).fits) o
  rw [j,sub_add_cancel] at r
  exact r

end
end FastLDMI.Stability
