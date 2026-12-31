import NR53.PoolMask
import NR53.RecoverFees

/-! The cofactor and the collected mask from the same run form a physical branch answer. The witness is indexed by precisely the bits returned to the caller. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}
variable {n p : ℕ} {o : Results F IDs}
variable [DecidableEq F] {r : Pool F} {E : Grid F} {g f : Child F IDs}
variable {V H : Type} [DecidableEq V] [Fintype V]
namespace Channels
variable {c : Channels F IDs V N} {Q : H → Tagged F (Fin N) (Fin p)}
  {a : V → H} {A : Form F (Fin N → F)}

section

omit [DecidableEq F] [DecidableEq V] [Fintype V] in
theorem tagged {u : V → Bundle F IDs}
    (l : ∀ i, Q (a i) (chosen p (u i).2.2) = c.member i (u i).2.2)
    (v : ∀ i, c.correct i (u i)) :
    Chosen Q a (fun i => chosen p (u i).2.2) (scalar u) (c.vec u) := by
  intro i
  rw [l]
  exact ⟨_,_,(v i).actual⟩

variable {I : Type} [Fintype I] {D : Family F (Fin N) I}
  {R : Hubs D H} {G : R.Resolution} {k : H}
  {U W : Mem (Space F (Fin N) V)} {e : Fin x.n ⊕ Fin x.n ≃ Gates V}
  {pin : Fin N} {z b : Fin N → F} {τ : Tags}

theorem named
    (q : c.internal.Given x r U W e noneChosen noneChosen g f)
    (s : Solved x r E noneChosen noneChosen g f o)
    (m : Display x r U W (Recover.combined (matrixForm D.form) (G.row k) z) E)
    (l : Labeled c e τ) (a₀ : c.internal.Placed x r e)
    (h : Function.Injective a) (p₀ : ∀ i, G.together k (a i)) (d : z pin = 0)
    (u : ∀ i, Q (a i) (c.internal.ids e o p i) = c.member i (c.internal.returned e o i).2.2) :
    let v := x.report r E o N pin.val τ
    Shot (mount G k pin b A Q (chosen p (collect p x.n o))) pin z v.1 (atN N v.2) := by
  have t := tagged (Q:=Q) (a:=a) (c:=c) (u:=c.internal.returned e o) u (q.genuine s)
  have w := t.report (B:=A) (f:=b) h p₀ d (branch_test q s m)
  have v := (packet_ok q s m l).result (branch_test q s m)
  dsimp only [Cofactor.up] at w
  rw [← v] at w
  dsimp only [report]
  rw [clear_out,Meaning.union_eq q.dim a₀ s]
  exact w

end

/-! Root witness with no bound on the number of prescribed singleton axes. The signed fee of the computed mask is the negative sum of the fixed prices. -/
section
variable {B : Form F (Fin N → F)} {S : Set H} {Z : Finset (Fin N)}
  {π σ : Fin N → ℤ} {pay : Fin p → ℤ} {block : H → Set (Fin p)}

theorem named_root {L M : Mem (Body F (Fin N) V)}
    {i : Fin x.n ⊕ Fin x.n ≃ Main Z V}
    (q : (c.fixedRoot Z).Given x r L M i noneChosen noneChosen g f)
    (u : Solved x r E noneChosen noneChosen g f o)
    (m : Display x r L M (cross B) E) (h : Function.Injective a) (v : ∀ j, a j ∈ S)
    (a₀ : (c.fixedRoot Z).Placed x r i)
    (l : ∀ j, Q (a j) ((c.fixedRoot Z).ids i o p j) =
      c.member j ((c.fixedRoot Z).returned i o j).2.2)
    (pr : Priced (fun j => forget (Q j)) S π σ) (k : Compatible π σ A B)
    (fees : ∀ j ∈ S, Recover.Priced (Q j) (block j) pay) (d : S.PairwiseDisjoint block) :
    let u := chosen p (collect p x.n o)
    (∑ j ∈ u, pay j) = -(∑ j ∈ Z, π j) ∧
      ∃ x y, Use Q S u (-(∑ j ∈ Z, π j)) (-(∑ j ∈ Z, σ j)) x y ∧
        vac (A.C (fixedAxes F Z * x)) ≠ 0 := by
  have t := tagged (Q:=Q) (a:=a) (c:=c) (u:=(c.fixedRoot Z).returned i o) l (q.genuine u)
  obtain ⟨w,b,x',y',g',t'⟩ := t.root (Z:=Z) (A:=B) h v (q.regular u m)
  obtain ⟨a',s'⟩ := (((fixed_grade π σ Z).product (pr.bound g'.join)).contract k).scalar
  rw [s'] at t'
  split at t'
  next eq =>
    have e : w = -(∑ j ∈ Z, π j) := by omega
    have b₀ := (a' t').2
    have f : b = -(∑ j ∈ Z, σ j) := by omega
    dsimp only
    rw [Meaning.union_eq q.dim a₀ u]
    exact ⟨(g'.priced fees d).2.symm.trans e,x',y',e ▸ f ▸ g',t'⟩
  · exact (t' rfl).elim

end

end Channels
end Pool

end NR53.Substitute
