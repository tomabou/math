import NR15.Tier.WireCompile
import NR53.LevelShown
/-! The direct contact at the first separation of a row and a column is corrected by at most one interval of scalar updates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {x : Cabinet F}
  {h h' : Fin n → Pile F} {i j k l : Fin n} {d e q b : ℕ}
  {σ τ : Fin n → ℕ} {a₀ a₁ root : Fin n → Fin n} {z : Key n}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n} {f : E}
variable (p : Sound n x)

section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

def Clean (n : ℕ) (x : Cabinet F) := ∀ i : Fin n, depth x i.val = 0 →
  ∀ k : Fin n, reading x i.val k.val 1 = 0

variable (o : Clean n x) (a : Active (row x n) (Front.paint n x.1.1) root (piles n x))
    (r : Reader.Binary root)
include o a r

theorem clean_empty
    (l : Slice x σ h a₀) (v : ∀ i k, a₀ i = a₀ k → root i = root k) :
    Shown x σ σ (Board.initial F (Front.paint n x.1.1) π) Empty.elim := by
  intro i k d t u w _ _ y z
  change (0 : F) = _
  by_cases e : a₀ i = a₀ k
  · have b : depth x i.val = 0 := by
      by_contra! b
      have h := (a.equal i k (v i k e) (Nat.pos_of_ne_zero b)).symm.trans ((a.label i).mpr y)
      exact Bool.false_ne_true (z.symm.trans ((a.label k).mp h))
    have q : σ i = 0 := Nat.eq_zero_of_le_zero ((l.depth i).trans_eq b)
    have m : σ (a₀ i) = 0 := (l.uniform _ _ (l.own p i)).trans q
    have sm : ¬ IndexStack.wide (a₀ i) (fiber a₀ (a₀ i)) := by
      rintro ⟨s,t,g,c,u,w,j⟩
      exact j (r _ _ _ (v _ _ ((show a₀ s = a₀ i from g).trans (l.own p i).symm))
        (v _ _ ((show a₀ t = a₀ i from c).trans (l.own p i).symm)) u w)
    unfold outer
    dsimp only
    split
    next g =>
      have y := bound_contact p k i
      rw [symmetric p k i,b] at y
      have ll : boundary x i.val k.val = 1 := Nat.le_antisymm y (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt g.1))
      have w := drift_idle (b:=1) p l (l.own p i) e.symm (by omega) (fun h => (sm h).elim) i
      rw [m,zero_add,drift_end] at w
      rw [ll,q,w,o i b k,sub_zero]
    rfl
  exact (outer_outside p l e d t _).symm

theorem clean_shown (y : Cached n x)
    (tr : Evolution F (row x n) root (Front.paint n x.1.1) h a₀ π T D g)
    (l : Slice x σ h a₀) : Shown x σ σ T g := by
  induction tr generalizing σ with
  | base _ v => exact clean_empty p o a r l v
  | fresh t prev b q ih =>
    have v := l.pull p (opening t.fixed t.branch)
    exact shown_new p l t (shown_place p l t (ports p prev v t.old) (ih v)) b q
  | again t prev b q ih =>
    have v := l.pull p (opening t.fixed t.branch)
    have c := ports p prev v t.old
    exact shown_again p y l t c (shown_place p l t c (ih v)) b q
  | reset t prev b _ ih =>
    have v := l.pull p (opening t.fixed t.branch)
    exact shown_reset p l t (shown_place p l t (ports p prev v t.old) (ih v)) b

end
end NR53.Phys.Bands.Level
