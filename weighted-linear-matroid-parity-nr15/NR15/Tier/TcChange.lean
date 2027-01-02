import NR15.Tier.TcSmall
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.TwinTree
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : ℕ}

theorem Short.change (u : Short p h S i) (b : ∀ k ∈ S, Same (h k) (h' k))
    (e : ∀ k ∈ S, 0 < (h k).2.1 → underPrice p h i k = underPrice q h' i k) :
    Short q h' S i := by
  induction u generalizing q h' with
  | flat a => exact .flat fun k t => (b k t).height.symm.trans (a k t)
  | @tall p h S i a c d y ih =>
    have z (k) (t : k ∈ S) := (b k t).top (c _ t)
    have m (k) (t : k ∈ S) := e k t (c _ t)
    have f (j) : childAt h' S j = childAt h S j := by
      ext k
      exact and_congr_right fun v => by rw [(z _ v).2.1]
    refine .tall a (fun k t => (c k t).trans_eq (b k t).height) ?_ ?_
    · intro j l
      have x := d _ l
      exact ⟨fun k t => (b k t).height.symm.trans (x.one k t),
        fun k t => (z _ t).2.1.symm.trans (x.pins k t),
        fun k t => (z _ t).1.symm.trans (x.lens k t),
        (z _ a).2.2.symm.trans x.zero,
        fun k t => (m _ t).symm.trans ((x.tie k t).trans (m _ a))⟩
    intro j l
    rw [f] at l ⊢
    refine ih j l (fun k t => (b _ t.1).pop) ?_
    intro k t _
    have w := (z _ t.1).1
    change ((lower h) k).1 = ((lower h') k).1 at w
    exact if_congr Iff.rfl (by rw [m k t.1,w]) (by rw [m k t.1,w])

theorem Short.equal (u : Short p h S i)
    (b : ∀ k ∈ S, Same (h k) (h' k))
    (e : ∀ k ∈ S, p k = q k)
    (f : ∀ k ∈ S, (h k).1 = (h' k).1) : Short q h' S i := by
  apply u.change b
  intro k t _
  simp [underPrice,e k t,f k t]

theorem Short.unit (u : Short p h S i) (w : duo S i j) (v : 0 < (h i).2.1) :
    Unary p h S i := by
  cases u with
  | flat a => exact (v.ne (a i w.1).symm).elim
  | tall _ _ d _ => exact d _ w

theorem Short.gap (u : Short p h S i) (w : duo S i j) (v : 0 < (h i).2.1) :
    p i - p j = (h i).1 + ((h j).1 : ℤ) := by
  have a := (u.unit w v).tie j w.2.1
  rw [underPrice,underPrice,ite_eq_right w.2.2.1.symm,ite_eq_left rfl] at a
  omega

theorem Short.fresh (u : Short p h S i) (w : duo S i j) (d : p i = p j)
    (t : TrueDepth (h i)) (k) (e : k ∈ S) : (h k).2.1 = 0 := by
  cases u with
  | flat a => exact a k e
  | tall a b f y =>
    have z := (Short.tall a b f y).gap w (b _ w.1)
    have l := b _ w.1
    have r := t.head.mp (by omega)
    omega

end NR15.TwinTree
