import NR53.CondorSet
import NR53.PoolNamed

/-! Recover the physical matrix and normalized vector for any local price-filtered row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Substitute.Pool.Channels
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}
variable {n p : ℕ} {o : Results F IDs}
variable [DecidableEq F] {r : Pool F} {E : Grid F} {g f : Child F IDs}
variable {V H : Type} [DecidableEq V] [Fintype V]
variable {c : Channels F IDs V N} {Q : H → Tagged F (Fin N) (Fin p)}
  {a : V → H} {A : Form F (Fin N → F)}
variable {I : Type} [Fintype I] {D : Family F (Fin N) I}
  {R : Hubs D H} {S : Set H} {d₀ : Fin N → F}
  {U W : Mem (Space F (Fin N) V)} {e : Fin x.n ⊕ Fin x.n ≃ Gates V}
  {pin : Fin N} {z b : Fin N → F} {τ : Tags}

section

theorem set_test
    (q : c.internal.Given x r U W e noneChosen noneChosen g f) (s : Solved x r E noneChosen noneChosen g f o)
    (m : Display x r U W (Recover.combined (matrixForm D.form) d₀ z) E) :
    let B := c.internal.returned e o
    Test (Cofactor.merged (matrixForm D.form) (scalar B) (c.vec B))
      (Cofactor.project (c.vec B) d₀) (Cofactor.project (c.vec B) z) 0 :=
  (Recover.test _ _ _ _ _).mp (q.regular s m)

variable (q : c.internal.Given x r U W e noneChosen noneChosen g f) (s : Solved x r E noneChosen noneChosen g f o)
  (m : Display x r U W (Recover.combined (matrixForm D.form) d₀ z) E)
  (l : Labeled c e τ)
include q s m l

theorem set_packet :
    let B := c.internal.returned e o
    let M := c.vec B
    let A := matrixForm D.form
    Cofactor.Encoded (x.packet r E o N τ)
      (border (Cofactor.inside A (scalar B) M d₀) (Skew.cons 0 (Cofactor.project M z)))
      M (slot e) (Equiv.refl _) := by
  dsimp only
  refine ⟨?_,l.test,l.source,?_⟩
  · rw [← Recover.expressed]
    exact m.matrix (q.shows s)
  · intro i j
    change rectangle N (x.n+x.n) (projectAt τ x.n o) i.val (slot e j).val = _
    rw [rectangle_in _ i.isLt (slot e j).isLt]
    exact l.read o i j

end

/-! Combine the two tables and the cofactor output with the selected support of this local set. -/
theorem set_named
    (q : c.internal.Given x r U W e noneChosen noneChosen g f)
    (s : Solved x r E noneChosen noneChosen g f o)
    (m : Display x r U W (Recover.combined (matrixForm D.form) d₀ z) E)
    (l : Labeled c e τ) (a₀ : c.internal.Placed x r e)
    (h : Function.Injective a) (p₀ : ∀ i, a i ∈ S) (d : z pin = 0)
    (u : ∀ i, Q (a i) (c.internal.ids e o p i) = c.member i (c.internal.returned e o i).2.2) :
    let v := x.report r E o N pin.val τ
    Shot (onSet R S d₀ pin b A Q (chosen p (collect p x.n o))) pin z v.1 (atN N v.2) := by
  have t := tagged (Q:=Q) (a:=a) (c:=c) (u:=c.internal.returned e o) u (q.genuine s)
  have w := t.at_set (R:=R) (B:=A) (f:=b) h p₀ d (set_test q s m)
  have v := (set_packet q s m l).result (set_test q s m)
  dsimp only [Cofactor.up] at w
  rw [← v] at w
  dsimp only [report]
  rw [clear_out,Meaning.union_eq q.dim a₀ s]
  exact w

end NR53.Substitute.Pool.Channels
