import NR15.Tier.LbStore
import NR53.GrebeReturn
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw
open Matrix Finset Module Skew Substitute Substitute.Pool Cofactor NR53.Wedge.Recover
open NR53.Recovery NR53.Recovery.Deck
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V] {x : Deck}
  {N j k : ℕ} {b : Bool} {f : V × Bool → ℕ} {μ : Mem (Body F (Fin N) V)}
  {P : V → IDs → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {g : Bool → Child F IDs} {i : V}
  {p s : V → Fin N → ℤ} {L : V → Set (Fin N)} {D : Grid F}

open NR53.Wedge.Spin.Deferred.Blocks
variable [DecidableEq F] {J : Type*} {X : Type} {T : J → ℝ} {δ : ℝ}
variable {solver : Book.Solver F} {C m W : ℕ} {Q : V → Tagged F (Fin N) (Fin m)}
variable {q : Blocks.Task F} {w : Mem ℝ}

variable {r U v : ℕ} {t : ℝ}

structure FitsArea (Q : V → Tagged F (Fin N) (Fin m)) (L : V → Set (Fin N)) : Prop where
  localMask : ∀ i J x y, Q i J 0 0 x y → ∀ j ∈ J, ∃ a ∈ L i, a.val = j.val
  apart : ∀ i j, i ≠ j → Disjoint (L i) (L j)

theorem cover {X Y : Pool F} {U Z : Mem (Body F (Fin N) V)} {E : Grid F}
    {e : Fin X.n ⊕ Fin X.n ≃ V × Bool} {g f : Child F IDs} {o : Results F IDs}
    (c : Seated h (callback Q) A X Y U Z E e noneChosen noneChosen g f)
    (r : Pool.Solved X Y E noneChosen noneChosen g f o)
    (a : (reading h (callback Q)).Placed X Y e)
    (x : FitsArea Q L) {d : ℝ} (b : 1 ≤ d) :
    (∃ y, Every Q Set.univ (chosen m (collect m X.n o)) y ∧ vac (A.C y) ≠ 0) ∧
      Pool.charges m X.n Y.n o (excess d) ≤ excess d (chosen m (collect m X.n o)).card := by
  refine ⟨c.every r a (fun _ _ => rfl),?_⟩
  let z := reading h (callback Q)
  have mem (i : V) (j : Fin m) (u : j ∈ z.ids e o m i) : ∃ a ∈ L i, a.val = j.val := by
    obtain ⟨g,_,_,k⟩ := (c.result r).1 i
    exact x.localMask i _ g _ k j u
  apply (le_add_of_nonneg_left (excess_nn d 0)).trans
  apply root_charges b c.dim a r
  intro i _ j _ ne
  refine disjoint_left.mpr (fun k u v => ?_)
  obtain ⟨l,h,w⟩ := mem i k u
  obtain ⟨q,r,t⟩ := mem j k v
  exact Set.disjoint_left.mp (x.apart i j ne) h ((Fin.ext (t.trans w.symm)) ▸ r)

def charge (δ : ℝ) (r U v W n k : ℕ) (w : ℝ) :=
  Recovery.Upper.unitFee (9/4+δ) * Recovery.Upper.amount ((9/4+δ)-1) r U v +
    (w+w) + Recovery.Upper.stake (9/4+δ) W k + (n:ℝ)+1

structure Scope (q : Blocks.Task F) (w : Mem ℝ) (h : V → Fin N) (r U v : ℕ) (t : ℝ) :
    Prop where
  height : (rows q.1.1).card + 2*Fintype.card V + 1 ≤ r
  width : 3*N+1 ≤ U
  names : q.2.1 ≤ U
  payload : r ≤ U
  roots : Fintype.card V ≤ v
  time : ∑ i, max 0 (w (h i).val) ≤ t

namespace Stored
variable (a : Stored δ W q w h L p s Q A)
include a

theorem size (j : Scope q w h r U v t) :
    Recovery.Upper.Slender r U ((board q).pool true F) ((board q).pool false F) := by
  have u := j.height
  have y := j.width
  have e := a.positions
  have f := Fintype.card_le_of_injective h e.inj
  rw [Fintype.card_fin] at f
  have n : ∀ b, (board q).n b = Fintype.card V := e.slots a.outside
  have g : (board q).1 = N+N := e.dim
  have a : (board q).t true ≤ r := by
    have k : (board q).t true ≤ (rows q.1.1).card + Fintype.card V + (board q).n true :=
      e.tall
    rw [n] at k;omega
  have s₀ : ∀ b, (board q).t b ≤ U := by
    intro b
    have k : (board q).t b ≤ (board q).1 + (board q).n b := e.unique.size b
    rw [n,g] at k;omega
  refine ⟨by omega,j.payload,(n false).trans (n true).symm,?_,?_,?_,?_⟩
  · change (board q).n true + (board q).n true ≤ _
    rw [n];omega
  · exact (s₀ true).trans (by omega)
  · exact (Nat.mul_le_mul a (s₀ false)).trans (by omega)
  exact (s₀ false).trans (by omega)

theorem cover_bound [Nonempty V] (e : Book.Double.Solves δ solver C) (d : 0 < δ)
    (x : FitsArea Q L) :
    (∃ y, Every Q Set.univ (chosen m (commit solver q)) y ∧ vac (A.C y) ≠ 0) ∧
      Pool.charges q.2.1 ((board q).n true) ((board q).n false) (choice solver q)
        (excess ((9/4+δ)-1)) ≤ excess ((9/4+δ)-1) (chosen m (commit solver q)).card := by
  let j := requests solver (fun _ : Unit => q) (fun _ => 0)
  have z : (j true).Setup (j false) (fun _ => contacts q) := fun _ => a.run e
  have o := z.solved (square_product F δ d) (by linarith) ()
  have u := a.positions
  have g := ((u.contents F).seated (u.display a.outside) (a.supplies e))
  unfold commit
  rw [a.count]
  exact cover g o ((u.contents F).placed _ (callback Q)) x (by linarith)

end Stored
end NR53.Wedge.Spin.Deferred.Thaw

