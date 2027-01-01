import FastLDMI.Tier.Tiny.Inject

/-! # Monotone change of basis and transformation of all external rows -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {v : Twig V K} {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


open Isle

def Cross (c : V → Prop) (x y : Store V K) (L M : Polar.Change V K)
    (E E' : Matrix W V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span c e →
    ∃ H : Matrix U U K, IsUnit H.det ∧
      Respects (x.q ∘ e) (y.q ∘ e) H⁻¹ ∧
      slide (y.B.submatrix e e) * block e M = Polar.basis H * block e L ∧
      E'.submatrix id e = E.submatrix id e * H⁻¹

theorem cross {E E' : Matrix W V K}
    (z : Component c L X)
    (g : Glued (Q.plain X) c y.toBed A M)
    (k : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span c e →
      Rise.Repaired e c (P.plain X) (Q.plain X) x y (zBlock L) A ∧
      E'.submatrix id e = E.submatrix id e * Rise.bridge A (zBlock L) e) :
    Cross c x y L M E E' := by
  intro U _ _ e s
  obtain ⟨r,b⟩ := k s
  have v := r.old.unit s
  refine ⟨_,Rise.bridge_unit v (r.new.unit s),?_,?_,?_⟩
  · rw [Rise.bridge_inv v]
    exact r.above.above
  · rw [g.assemble r.new.toSurface s,z s,screen,screen,←Matrix.mul_assoc,
      basis_mul,Rise.bridge,Matrix.mul_assoc,nonsing_inv_mul _ v,Matrix.mul_one]
    rfl
  rw [Rise.bridge_inv v,b]

structure Fixed (m : ℕ) (Q : Book V K) (Y : Bin V K) (C : Finset V) (x : Store V K)
    (L : Polar.Change V K) (E : Matrix W V K) (out : Store V K × Matrix W V K) :
    Prop where
  normal : Normal m Y (inside C) out.1
  sound : ∃ M, Cache Q Y (inside C) out.1 M ∧ Cross (inside C) x out.1 L M E out.2
  clear : ∀ s, Clear Y (inside C) out.1 s

theorem fixed {E E' : Matrix W V K}
    (p₀ : Pocket m P Y C h x L) (z : Component (inside C) L X)
    (a : Alt X) (t : Q.offset = P.offset)
    (u : FastLDMI.Small.Done m (P.plain X) (Q.plain X) C x (zBlock L) E (y,E')) :
    Fixed m Q Y C x L E (y,E') := by
  obtain ⟨n,A,k⟩ := u
  have e : Space Q Y (inside C) X :=
    ⟨p₀.empty,t.symm ▸ p₀.stored.unspent p₀.empty,a⟩
  classical
  obtain ⟨M,g,b⟩ := e.enter (k (Span.subtype (inside C))).1.new
  exact ⟨change n (fun _ _ => rfl) e.empty,⟨M,g,cross z b k⟩,
    fun s i v => guard (g.stored i v) (fun _ j => e.empty _ j.1) s⟩

end
end FastLDMI.Tier.Tiny
