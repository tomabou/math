import NR15.Tier.HbCabin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

open Pins
namespace Roof
variable {i : J} {V : Type} [Fintype V] [DecidableEq V]
  {r : Visit F}


theorem checked (i : Decks F) : Work ((mount F).arg i) ((mount F).zone i) := by
  rcases i with i|i
  · exact work (in_budget i)
  exact i.property.some.prep

theorem allocated (e : 2 < s) :
    Upper.Allocated (active (mount F) e) (books F s) s := by
  let w := mount F
  let l := books F s
  let a := Double.allocated (w:=atlas F) in_budget (fun i => (in_origin i).some) e
  let h (i : Decks F) := checked i
  refine ⟨(prepare w s (fun i => max (l.prepaid i) (l.degree i)) h).mono ?_,
    paid_tip (Subtype.val : Terminal F → Argument F),
    fun _ => le_add_of_nonneg_left (Nat.cast_nonneg _),
    ⟨branch,Fixed.var.fst.snd.fst.fst,fun i => (h i).active,Subtype.property⟩,
    ?_,?_,?_,?_,?_,?_,?_,fun i => (h i).mass⟩
  · rintro (i|i)
    · exact le_rfl
    exact prepay _ _ _
  · rintro (i|i)
    · exact a.lengths i
    exact slender i.property.some.shape i.val.region.shape.le
  · intro i
    change count (w.arg i) ≤ 64*(w.zone i).N
    have y := (h i).labels
    unfold w
    omega
  · intro i
    change (sheet (w.arg i)).1 ≤ 64*(w.zone i).N+2
    have y := (h i).maxDeck
    have t := (h i).bound
    unfold w
    omega
  · intro i
    change size (w.arg i) ≤ 64*(w.zone i).N
    have y := (h i).bound
    unfold w
    omega
  · rintro (i|i)
    · exact a.rank i
    exact Recovery.rank _ _ _ ((Nat.le_add_right _ _).trans i.property.some.shape.short)
  · rintro (i|i)
    · exact a.degree i
    exact Nat.le_succ_of_le (le_max_left _ _)
  rintro (i|i)
  · exact a.total i
  refine allocation (D:=shortPage (arrive i.val.arg)) e ?_ i.property.some.shares
  have g := i.property.some.shape
  exact (congrArg (_+·) g.same).le.trans g.short

def bill (s : ℝ) (z : Region) (a : Argument F) (y : Return F) :=
  price s z ((shortPage a).n true) + Upper.stake s (64*z.N) (Pool.chosen (count a) y.2.2).card

def Solves (δ : ℝ) (p : Solver F) (C : ℕ) :=
  ∀ (a : Argument F) (z : Region) (f : ℕ → Option z.H) (q : Return F → Prop),
    root a = true → Nonempty (Cabin a z f q) →
    q (p.run a).1 ∧ ((p.run a).2:ℝ) ≤ C * bill (9/4+δ) z a (p.run a).1

theorem program (F : Type) [Field F] [DecidableEq F] {δ : ℝ} (h : 0 < δ) :
    ∃ (p : Solver F) (C : ℕ), Solves δ p C := by
  have e : 2 < 9/4+δ := by linarith
  let v := network F e
  obtain ⟨p,C,b⟩ := v.light_execute e (allocated e) (square_product F δ h) Book.empty
  refine ⟨p,C,fun a z f q y w => ?_⟩
  let i : Roofed F := ⟨⟨a,z,f,q⟩,by
    change Nonempty (Cabin (arrive a) z f q)
    rwa [arrive_root y]⟩
  have k : (p.run a).1 = _ := (b (.inr i)).1
  rw [k]
  refine ⟨v.claim (.inr i),?_⟩
  have u : ((p.run a).2:ℝ) ≤ C * (price (9/4+δ) z ((shortPage (arrive a)).n true) +
      Upper.stake (9/4+δ) (64*z.N) (Pool.chosen (count a)
      (((active (mount F) e).plan v.resolve).val (.inr i)).2.2).card) := (b (.inr i)).2
  rw [arrive_root y] at u
  exact u

end Roof
end NR53.Recovery.Book.Double
