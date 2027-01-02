import NR53.BookPromote

/-! D.3. Charge a call by the subtree actually visited. In particular, independent calls do not pay repeatedly for the entire recovery forest. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Contacts Substitute Substitute.Pool
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
  {X A Y U V W : Type} {J K : Type*}

section

namespace Plan
open Branch
variable {p : Plan F X A Y U V J K}
    (h : 0 < δ) (s : p.Shape δ) (w : p.Handling δ) (g : p.Routes δ)
include h s w g

theorem paid_time (x : Blank F X) (a : Blank F A) (y : Blank F Y)
    (u : Blank F U) (v : Blank F V) :
    Paid F p.arg p.val (fun i => (p.region i).time δ) := by
  have e := assembled h s w g
  have b : Budget fun i => (p.region i).time δ := fun i => (p.region i).time_pos h
  have z := w.mass.thenFixed (fixed_fuel Fixed.var) b
  have t : Paid F p.arg p.val (fun i => (p.region i).time δ) :=
    (Paid.input.pair z).seq (e.paid (square_product F δ h) (by linarith)
      x a y u v (fun i : J => Sum.inl i) (fun i => fuel (p.region i).m)
      (fun i => (p.region i).depth))
  exact t

end Plan

open _root_.NR53.Recovery.Labels

theorem Stem.Contract.Valid.paid_time {s : Stem F W J K}
    {r : s.Contract} (v : r.Valid δ) (h : 0 < δ) (p : s.Bounded δ) (w : Branch.Blank F W) :
    Paid F s.arg (s.plan v.resolve).val (fun i => (s.region i).time δ) := by
  have l := v.layout h p
  exact Plan.paid_time h l.shape (l.handling h) l.routes
    (nameBlank w).mem (nameBlank w).mem (.mem .bit)
    ((nameBlank w).pair (.mem .nil)) valBlank

end

/-! D.3. A uniform executable P.13 answer and its local bound for every installed cut, including repeated-pivot jumps. -/
section
open _root_.NR53.Recovery.Labels
namespace Book

abbrev Solver (F : Type) [Field F] [DecidableEq F] := Code F (Argument F) (Return F)

def HandlesTime (δ : ℝ) (p : Solver F) (C : ℕ) :=
  ∀ (a : Argument F) (z : Region) (q : Return F → Prop), Serves a z q →
    q (p.run a).1 ∧ ((p.run a).2:ℝ) ≤ C * z.time δ

theorem time_program (F : Type) [Field F] [DecidableEq F] (h : 0 < δ) :
    ∃ (p : Solver F) (C : ℕ), HandlesTime δ p C := by
  let w := atlas F
  have n (i) : Nonempty (Node w i) := (in_origin i).node
  have r : w.Legal := Directory.legal_of w in_budget n
  let d := fun i => (n i).some.descent h r
  have t := Stem.valid d (fun _ => rfl)
  obtain ⟨p,C,u⟩ := t.paid_time h (r.bounded h d) empty
  refine ⟨p,C,?_⟩
  intro a z y w₀
  obtain ⟨i,rfl,rfl,l⟩ := w₀.found Set.Subset.rfl
  have k := u i
  refine ⟨l _ ?_,k.2⟩
  exact k.1.symm ▸ t.claim i

end Book
end

end NR53.Recovery
