import NR53.RecordPair
import NR53.LookDepth
import NR53.MergeView

/-! Current physical chart read from array entries. The
history predicate depends on actual records and is independent
of the chosen abstract names of the current parts. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}

variable [DecidableEq F] {z : Cabinet F}
open Reprice
variable {K : Type} {τ : Task K n} {S : Finset K}

def currentPin (n : ℕ) (x : Cabinet F) (i : Fin n) :=
  if q : x.1.1.1.1.2.1 i.val < n then (⟨x.1.1.1.1.2.1 i.val,q⟩ : Fin n) else i

def entries (n : ℕ) (x : Cabinet F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => edge x.1.1.1.1 i.val j.val

def leafPrice (n : ℕ) (x : Cabinet F) :=
  startPrices (piles n x) (currentPin n x) (evalAt n x.1.1.1.2)

structure History (τ : Task K n) (A : Matrix (Fin n) (Fin n) F)
    (s : Fin n → ℤ) (z : Cabinet F) (S : Finset K) : Prop where
  physical : ∃ u, View A (Recording.label τ) (piles n z) (currentPin n z) (entries n z) u
  depth : ∀ i, TrueDepth (piles n z i)
  paint : Front.paint n z.1.1 = s
  fee : ∀ k ∈ S, leafPrice n z (τ.fst k) + leafPrice n z (τ.snd k) = τ.toll k

omit [DecidableEq F] [Fintype U] in
theorem printed (q : InputOK R z.1.1.1.1) : currentPin n z = Wedge.home R ∧ entries n z = D.B := by
  constructor
  · funext i
    simp [currentPin,q.hub,Wedge.home]
  ext i j
  exact q.mat i j

namespace StepView
variable (w : Look R z P)
include w

theorem fresh (q : View A root (piles n z) (Wedge.home R) D.B u) :
    ∃ v, View A root (piles n (hopBack z)) (Wedge.home w.peel.hubs) w.peel.family.B v := by
  have m : View A root w.stored (Wedge.home w.parts) (w.guide.outside D.B)
      (w.guide.forward ∘ u) :=
    Recording.step w.guide D.form z.1.1.1.1 w.state.root.data.mat q
  rw [newpile w]
  exact Released.real_view w.peel m (w.guide.clean D.form D.c)

theorem quote (i : Fin n) :
    leafPrice n (hopBack z) i = leafPrice n z i +
      Recording.shift w.guide i (piles n z) (elapsed z) := by
  rw [leafPrice,leafPrice,(printed w.state.root.data).1,(printed w.next.root.data).1,newpile w]
  change startPrices w.peel.pile (Wedge.home w.peel.hubs) (evalAt n (climb z).1.1.1.2) i = _
  rw [Released.price w.peel (fun i v => (released w i v).1),w.priced]
  exact Recording.original _ _ _ _ _ _ (bounds w i)

end StepView
end NR53.Phys
