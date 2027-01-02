import NR15.Tier.JeLaunch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Recovery Rack Recovery.Book Recovery.Extract Recovery.Book.Double
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
variable {π σ : Fin x.n → ℤ} {v : Mem ℤ} {c : Mem ℕ} {d : Deck}
variable {g : Grid F} {t : ℕ} {r : Register F} {z : Region} {f : ℕ → Option z.H}
  {y : Ordinary.Answer}
open Wedge Recover
variable [DecidableEq F] {Q : H → Tagged F (Fin x.n) (Fin r.1.2)}
  {cost : Fin r.1.2 → ℤ} {A : Form F (Fin x.n → F)} {L : H → Set (Fin r.1.2)}

open Mid
variable [Fintype U] {h : Ready x R S}
  {δ : ℝ} {solve : Book.Solver F} {k : ℕ}


def Accepted (x : Board) {D : Skew.Family F (Fin x.n) U} (R : Hubs D H)
    (S : Set H) (π σ : Fin x.n → ℤ) (A : Form F (Fin x.n → F))
    {p : ℕ} (Q : H → Tagged F (Fin x.n) (Fin p)) (cost : Fin p → ℤ)
    (b : Choice) : Prop :=
  (b.1 = true → ∃ Z : Finset (Fin x.n), Z ⊆ x.available ∧ Z.card = 2 ∧
    (∀ i : Fin x.n, b.2.1 i.val = true ↔ i ∈ Z) ∧
      Groups.Result Q S Z π σ A cost ((0:F),fun _ => 0,b.2.2)) ∧
  (b.1 ≠ true → ∀ Z : Finset (Fin x.n), Z ⊆ x.available → Z.Nonempty →
    ¬ ∃ v, Mix (virtuals R) S v ∧ testAxes (matrixForm D.form) Z v ≠ 0)

structure Launch.Allowed (a : Launch F) (solve : Solver F) (s : ℝ) (z : Region)
    (k : ℕ) : Prop where
  axes : a.table.n ≤ z.N
  rows : (a.table.bloom a.2.1).r ≤ 5*z.m
  span : Ordinary.spanSize (a.table.bloom a.2.1).baseInput ≤ 13*z.N
  out : a.reply.1 = true → ((solve.run a.job).2:ℝ) ≤
    k * tariff s z.m z.N (a.total solve)

theorem Launch.paid_of {I : Type*} (a : I → Launch F) (solve : Solver F) {s : ℝ}
    (e : 2 < s) (z : I → Region)
    (h : ∀ i, (a i).Allowed solve s (z i) k) :
    Paid F a (fun i => (a i).answer solve) (fun i => tariff s (z i).m (z i).N ((a i).total solve)) := by
  refine Launch.paid a solve ?_ ?_ ?_ k (fun i => (h i).out)
  · exact fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (funded e ..)
  · exact fun i => (add_le_add_left (Nat.cast_le.mpr (h i).axes) _).trans (funded e ..)
  exact fun i => initialization_le e _ (h i).rows (h i).span

namespace Junction
variable (w : Junction x r t z R S π σ A Q cost L f)
include w

theorem assess (a : Ready.Access h g) (p : 0 < δ) (s : Roof.Solves δ solve k) :
    let j : Launch F := (t,g,x,r)
    j.Allowed solve (9/4+δ) z k ∧ Accepted x R S π σ A Q cost (j.answer solve) := by
  let j : Launch F := (t,g,x,r)
  obtain ⟨o⟩ := h.numbered_lit g
  obtain ⟨m,_,l⟩ := h.compact_lit g
  have u := m.trans (Nat.mul_le_mul_left _ w.rows)
  have d := l.trans (Nat.mul_le_mul_left _ w.axes)
  have e : 2 < 9/4 + δ := by linarith
  by_cases b : (x.go g).1 = true
  · obtain ⟨v,q,y⟩ := Board.won b
    have c : Loom.Nearest (x:=x.bloom g) (d:=h.fan) (h.rack_lit o) D.B (x.go g).2 := by
      rw [y];exact (Ready.describes_lit a o).success D.form v q
    obtain ⟨two,res,bound,small⟩ := w.run a o c s
    have r₀ : j.reply.1 = true := b
    have r₁ : j.answer solve =
        (true,x.chosenUnits j.job,(solve.run j.job).1.2.2) := if_pos r₀
    refine ⟨⟨w.axes,u,d,?_⟩,?_,fun h => False.elim (h (congrArg Prod.fst r₁))⟩
    · intro _
      change _ ≤ k * tariff _ _ _ (j.total solve)
      unfold Launch.total
      rw [r₁]
      exact bound.trans (mul_le_mul_of_nonneg_left (invoice (a:=j.job)
        (y:=(solve.run j.job).1) e small) (Nat.cast_nonneg _))
    intro _
    refine ⟨_,h.units_offered o _,two,?_,?_⟩
    · intro i
      rw [r₁]
      exact Ready.units_read a o r t _ _
    rw [r₁]
    exact res
  have r₀ : j.reply.1 ≠ true := b
  have r₁ : j.answer solve = (false,fun _ => false,fun _ => false) := if_neg r₀
  exact ⟨⟨w.axes,u,d,fun h => (b h).elim⟩,
    fun h => False.elim (Bool.false_ne_true ((congrArg Prod.fst r₁).symm.trans h)),
    fun _ _ m y => Ready.refusal a o (Board.lost b) m y⟩

end Junction

end NR53.Packing
