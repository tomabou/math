import FastLDMI.Blocking.Column
import FastLDMI.Blocking.ThinCode

/-!
The witness rows of one retained edge. The two pivot indices suffice
for every output test and every subsequent dead-row probe.
-/

namespace FastLDMI.Blocking.Forest
open Root Sparse Finset

abbrev Pair (I : Type) := Option (I × Option I)

def picked {I : Type} (p : Pair I) (i : I) :=
  match p with
  | none => False
  | some (j,k) => i = j ∨ k = some i

variable {X I K : Type} [Field K]

inductive Basis (A : I → Prop) (B : I → X → K) (x y : X) : Pair I → Prop where
  | zero (hx : ¬live A B x) (hy : ¬live A B y) : Basis A B x y none
  | one {i : I} (hi : A i) (u : B i x ≠ 0 ∨ B i y ≠ 0) (d : Dep A B x y) :
      Basis A B x y (some (i,none))
  | two {i j : I} (hi : A i) (hj : A j) (d : minor B i j x y ≠ 0) :
      Basis A B x y (some (i,some j))

variable {A : I → Prop} {B : I → X → K} {x y : X} {p : Pair I} {i j : I}

theorem Basis.flip (b : Basis A B x y p) : Basis A B y x p := by
  cases b with
  | zero a b => exact .zero b a
  | one h e d => exact .one h e.symm d.symm
  | two a b d => exact .two a b (minor_swap d)

theorem Basis.member (b : Basis A B x y p) (e : picked p i) :
    A i ∧ (B i x ≠ 0 ∨ B i y ≠ 0) := by
  cases b with
  | zero => exact False.elim e
  | one h u d =>
    simp [picked] at e; subst i
    exact ⟨h,u⟩
  | two hi hj d =>
    rw [minor_transpose] at d
    simp [picked] at e
    rcases e with rfl|rfl
    · exact ⟨hi,minor_col d⟩
    exact ⟨hj,minor_col (minor_swap d)⟩

theorem Basis.all (b : Basis A B x y p) (v : K × K)
    (kills : ∀ i, picked p i → cross (pairAt B x y i) v = 0) :
    ∀ i, A i → cross (pairAt B x y i) v = 0 := by
  intro i hi
  cases b with
  | zero hx hy =>
    simp [cross,pairAt,no_live hx i hi,no_live hy i hi]
  | @one r hr u d =>
    have nz : pairAt B x y r ≠ 0 := by
      simp [pairAt,Prod.ext_iff]
      exact fun e => u.resolve_left (not_not.mpr e)
    exact cross_trans nz (d i hi r hr) (kills r (by simp [picked]))
  | @two r s hr hs d =>
    have z : v = 0 := by
      by_contra nz
      rcases cross_split d nz with u|u
      · exact u (kills _ (by simp [picked]))
      exact cross_swap u (kills _ (by simp [picked]))
    rw [z,cross_zero]

theorem Basis.eqn (b : Basis A B x y p) (z : X → K) :
    Eqn A B z x y ↔ ∀ i, picked p i → B i x * z y = B i y * z x := by
  refine ⟨fun w _ e => w _ (b.member e).1,?_⟩
  intro w i hi
  have v := b.all (z x,z y) (fun j e => sub_eq_zero.mpr (w j e)) i hi
  exact sub_eq_zero.mp v

theorem Basis.rows (b : Basis A B x y p) (i : I) :
    (∃ j, A j ∧ minor B i j x y ≠ 0) ↔ ∃ j, picked p j ∧ minor B i j x y ≠ 0 := by
  refine ⟨?_,fun ⟨j,hj,d⟩ => ⟨j,(b.member hj).1,d⟩⟩
  rintro ⟨j,hj,d⟩
  by_contra! bad
  have a := b.all (pairAt B x y i) (fun u hu => by rw [cross_rev,neg_eq_zero]; exact bad u hu) _ hj
  exact cross_swap d a

theorem Basis.failed (b : Basis A B x y p) (nz : B i x ≠ 0) (hy : live A B y)
    (miss : ∀ j, picked p j → minor B i j x y = 0) : B i y ≠ 0 := by
  obtain ⟨j,hj,n⟩ := hy
  have f := b.eqn (B i)
  have w : ∀ r, picked p r → B r x * B i y = B r y * B i x := by
    intro r hr
    have eq := sub_eq_zero.mp (miss r hr)
    simp only [pairAt] at eq
    rw [mul_comm,mul_comm (B r y)]
    exact eq.symm
  have e := f.mpr w j hj
  intro z
  rw [z,mul_zero] at e
  exact mul_ne_zero n nz e.symm

theorem Basis.active (b : Basis A B x y p) (hi : A i) (hj : A j)
    (d : minor B i j x y ≠ 0) : ∃ a c, p = some (a,some c) := by
  cases b with
  | zero hx hy =>
    exact False.elim (d (by simp [minor,cross,pairAt,no_live hx i hi,no_live hx j hj]))
  | one _ _ k => exact False.elim (d (k _ hi _ hj))
  | two => exact ⟨_,_,rfl⟩

end FastLDMI.Blocking.Forest
