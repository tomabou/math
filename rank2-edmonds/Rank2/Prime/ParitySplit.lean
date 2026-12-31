import Rank2.Prime.ParityAugment

/-! Partitioning by labels preserves the two-address structure. Every inner hole
belongs to one child, and the off-diagonal blocks contain no dummy terms. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset

variable {I J T K : Type} [Field K] [DecidableEq I] [DecidableEq J] [DecidableEq T]
    [Fintype I] [Fintype J] [Fintype T] {H : Panel T K} {c : T → K}
    {s : I → Bool} {t : J → Bool}

def grow (f : I → T) : Pair I → Pair T := fun u => (f u.1,u.2)

def sub (H : Panel T K) (f : I → T) (g : J → T) :=
  H.submatrix (grow f) (grow g)

theorem packet_sub (H : Panel T K) (u : T → Bool) (c : T → K) {f : I → T}
    (hf : Function.Injective f) :
    sub (packet H u c) f f = packet (sub H f f) (u ∘ f) (c ∘ f) := by
  ext i j : 1
  change packet H u c (grow f i) (grow f j) = _
  rw [packet_at,packet_at]
  simp only [sub,grow,dummy,skew,Matrix.of_apply,Matrix.submatrix_apply,hf.eq_iff,Function.comp_apply]
  rfl

theorem packet_off (H : Panel T K) (u : T → Bool) (c : T → K) {f : I → T} {g : J → T}
    (hf : ∀ i j, f i ≠ g j) :
    sub (packet H u c) f g =
      (tilt (u ∘ f) (c ∘ f))ᵀ * sub H f g * tilt (u ∘ g) (c ∘ g) := by
  ext i j : 1
  change packet H u c (grow f i) (grow g j) = _
  rw [packet_at,tilt_transpose,tilt,tilt,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [sub,grow,dummy,skew,Matrix.of_apply,Matrix.submatrix_apply,ite_eq_right (hf _ _),zero_add]
  rfl

namespace Cut

variable (e : I ⊕ J ≃ T)

def first (i : I) := e (.inl i)

def last (j : J) := e (.inr j)

def split : Pair I ⊕ Pair J ≃ Pair T :=
  (Equiv.sumProdDistrib I J (Fin 2)).symm.trans (e.prodCongr (Equiv.refl _))

def together (s : I → Bool) (t : J → Bool) : T → Bool :=
  fun i => Sum.elim s t (e.symm i)

omit [DecidableEq I] [DecidableEq J] [DecidableEq T] [Fintype I] [Fintype J] [Fintype T] in
@[simp] theorem first_take (s : I → Bool) (t : J → Bool) :
    together e s t ∘ first e = s := by
  funext i
  simp [first,together]

omit [DecidableEq I] [DecidableEq J] [DecidableEq T] [Fintype I] [Fintype J] [Fintype T] in
@[simp] theorem last_take (s : I → Bool) (t : J → Bool) :
    together e s t ∘ last e = t := by
  funext j
  simp [last,together]

def rest (H : Panel T K) (c : T → K) (s : I → Bool) :=
  transition (sub H (first e) (first e)) (sub H (first e) (last e))
    (sub H (last e) (first e)) (sub H (last e) (last e)) s (c ∘ first e)

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem blocks (H : Panel T K) (u : T → Bool) (c : T → K) :
    (packet H u c).submatrix (split e) (split e) =
      Matrix.fromBlocks (sub (packet H u c) (first e) (first e))
        (sub (packet H u c) (first e) (last e)) (sub (packet H u c) (last e) (first e))
        (sub (packet H u c) (last e) (last e)) := by
  ext i j : 1
  rcases i with i | i <;> rcases j with j | j <;> rfl

theorem join (hl : (packet (sub H (first e) (first e)) s (c ∘ first e)).det ≠ 0)
    (hr : (packet (rest e H c s) t (c ∘ last e)).det ≠ 0) :
    (packet H (together e s t) c).det ≠ 0 := by
  have hf : Function.Injective (first e) :=
    fun _ _ he => Sum.inl.inj (e.injective he)
  have hg : Function.Injective (last e) :=
    fun _ _ he => Sum.inr.inj (e.injective he)
  have ht : ∀ i j, first e i ≠ last e j := fun i j he => by cases e.injective he
  rw [← Matrix.det_submatrix_equiv_self (split e),blocks,packet_sub _ _ _ hf,
    packet_sub _ _ _ hg,packet_off _ _ _ ht,
    packet_off _ _ _ (fun j i => (ht i j).symm),first_take,last_take]
  apply Elim.block_det hl
  suffices hh : Elim.schur
      (packet (sub H (first e) (first e)) s (c ∘ first e))
      ((tilt s (c ∘ first e))ᵀ * sub H (first e) (last e) * tilt t (c ∘ last e))
      ((tilt t (c ∘ last e))ᵀ * sub H (last e) (first e) * tilt s (c ∘ first e))
      (packet (sub H (last e) (last e)) t (c ∘ last e)) =
      packet (rest e H c s) t (c ∘ last e) by rwa [hh]
  simp only [Elim.schur,rest,transition,packet,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,
    add_sub_assoc]

end Cut

end Rank2.Parity

