import NR53.LadderEnds

/-! In a surviving old full part the only passive coordinate is its old distinguished axis. Every granted pair for an old active member therefore contains that very axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)

section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}

theorem fixed_mate (_s : w.Timetable ρ Z) (h : w.fixedOld i)
    (d : ρ i < N) (g : w.guide.point j = w.guide.point i) (p : w.guide.velocity j = 1) :
    j ∈ w.eligible ρ Z N := by
  refine ⟨⟨i,h.2,d,((w.endTime.group _ _).mpr g).symm⟩,fun a => ?_⟩
  have := (w.guide.falls _).mpr a
  omega

end

/-! A surviving passive axis reached from an earlier old coordinate has an actual contact in the confirmed new prefix. Only linearity of the projection is used. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}

theorem heard_left (win : w.Window ρ N A) (d : w.BeforePart ρ N j)
    (c : ¬w.opening (w.parts.ofAxis j)) (p : w.guide.velocity j = 1)
    (a : w.guide.active i) (l : ρ i < N) (t : w.previous i j ≠ 0) :
    Heard w.afterData A σ j := by
  have e : Skew.axis F i ∈ (Submodule.span F (A.v '' {i | A.used i})).map w.project := by
    rw [win.span]
    exact Submodule.subset_span ⟨i,⟨a,l⟩,rfl⟩
  obtain ⟨y,h,k⟩ := e
  by_contra m
  have u (z) (v : z ∈ Submodule.span F (A.v '' {i | A.used i})) :
      w.project z ⬝ᵥ w.previous *ᵥ Skew.axis F j = 0 := by
    induction v using Submodule.span_induction with
    | mem _ q =>
      obtain ⟨r,b,rfl⟩ := q
      rw [← w.cross (w.before_apart d (win.room _ b)) (Guide.passive_ax p),w.survives c]
      change A.v r ⬝ᵥ w.afterData.B *ᵥ Skew.axis F j = 0
      rw [w.afterData.form.skew,neg_eq_zero,axis_dot]
      exact by_contra fun n => m ⟨_,_,Or.inr ⟨r,b,rfl,rfl⟩,n⟩
    | zero => rw [map_zero,zero_dotProduct]
    | add a b _ _ h l => rw [map_add,add_dotProduct,h,l,zero_add]
    | smul a b _ h => rw [map_smul,smul_dotProduct,h,smul_zero]
  have v := u y h
  rw [k,axis_dot] at v
  exact t ((dot_axis _ _).symm.trans v)

theorem heard_from (win : w.Window ρ N A) (d : w.BeforePart ρ N j)
    (c : ¬w.opening (w.parts.ofAxis j)) (p : w.guide.velocity j = 1)
    (l : m ≤ N) (u : FromLeft w.guide ρ m z) (t : z j ≠ 0) :
    Heard w.afterData A σ j := by
  rcases u with rfl|⟨i,a,g,rfl⟩
  · exact ⟨1,_,.inl ⟨rfl,rfl⟩,by
      change eqRow w.peel.family (hopBack x).1.1 j ≠ 0
      rw [w.source_first c p];exact t⟩
  · exact w.heard_left win d c p a (g.trans_le l) t

end

/-! At a new rank every protected but dormant active coordinate has an allowed passive alternative with an actual earlier contact. At the final cut all protected parts are live. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)

include s₀ g in
theorem next_valid (fr : Delayed.Frame V M A σ) (win : w.Window ρ N A) :
    Valid w.afterData w.afterHubs M A σ (w.eligible ρ Z (N+1)) w.fixedOld := by
  intro i e d a
  obtain ⟨j,m,z,u,p,b,l,t⟩ := g i d.2
  have h : ρ i < N+1 := (w.eligible_in s₀ e).2 d.2
  have r : m ≤ N := (b i d.2 rfl).trans (Nat.le_of_lt_succ h)
  have c := w.closed _ d.1
  have v : w.parts.ofAxis j = w.parts.ofAxis i := (w.endTime.group _ _).mpr u
  have f : w.BeforePart ρ N j := by
    rw [BeforePart,v]
    exact w.before_dead fr win c a
  refine ⟨j,w.fixed_mate s₀ d h u p,?_,w.same_child c v,
    w.heard_from win f (by rwa [v]) p r l t⟩
  intro h
  have := (w.guide.falls _).mpr h.2
  omega

theorem final_valid (fr : Delayed.Frame V M A σ) (win : w.Window ρ N A)
    (l : ∀ i, w.guide.active i → ρ i < N) :
    Valid w.afterData w.afterHubs M A σ Set.univ w.fixedOld :=
  fun i _ d a => False.elim (a (w.live_member fr win d.2 (w.closed _ d.1) (l i d.2)))

end

/-! Traces that close each rank and then the full unrestricted instance. The specification is independent of the mathematical resolution at the new endpoint. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)

inductive Stops (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free) :
    ℕ → Delayed.Desk F w.peel.Tops (Fin n) → ℕ → Prop where
  | zero : Stops ρ Z 0 (Delayed.Desk.init w.afterHubs) 0
  | next {N b t : ℕ} {u v : Delayed.Desk F w.peel.Tops (Fin n)} :
      Stops ρ Z N u b →
      Delayed.Chain w.afterHubs (w.eligible ρ Z (N+1)) w.fixedOld u v t →
      v.Done w.afterHubs (w.eligible ρ Z (N+1)) → Stops ρ Z (N+1) v (b+t)

structure Entire (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free)
    (N : ℕ) (u v : Delayed.Desk F w.peel.Tops (Fin n)) (b t : ℕ) : Prop where
  last : ∀ i, w.guide.active i → ρ i < N
  stops : w.Stops ρ Z N u b
  rest : Delayed.Chain w.afterHubs Set.univ w.fixedOld u v t
  done : v.Done w.afterHubs Set.univ

namespace Stops
variable {w} {b : ℕ} (d : w.Stops ρ Z N u b)
include d

theorem done : u.Done w.afterHubs (w.eligible ρ Z N) := by
  cases d with
  | zero =>
    rw [w.eligible_zero]
    exact ⟨fun _ h => False.elim h,fun _ h => False.elim h⟩
  | next _ _ h => exact h

theorem chain :
    Delayed.Chain w.afterHubs Set.univ w.fixedOld (Delayed.Desk.init w.afterHubs) u b := by
  induction d with
  | zero => exact .nil
  | next _ p _ ih => exact ih.trans (p.mono (Set.subset_univ _))

end Stops

end

/-! Induction over permission changes. Each cut has a sound completed book and all cuts share a single decreasing potential. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}

theorem initial_good (V : w.afterHubs.Resolution) (ρ : Fin n → ℕ)
    (Z : Fin n → Finset w.peel.Free) :
    Good V (w.eligible ρ Z 0) w.fixedOld (Delayed.Desk.init w.afterHubs) := by
  refine Good.init _ w.eligible_hubs ?_
  rw [w.eligible_zero]
  exact fun _ h => False.elim h

include g s₀

theorem lift_cut (a : Good V (w.eligible ρ Z N) w.fixedOld u)
    (d : u.Done w.afterHubs (w.eligible ρ Z N)) :
    Good V (w.eligible ρ Z (N+1)) w.fixedOld u :=
  a.enlarge (w.eligible_grow (Nat.le_succ _)) w.eligible_hubs
    (w.next_valid g s₀ a.frame (w.cut_window s₀ a d))

theorem state_at (V : w.afterHubs.Resolution) (d : w.Stops ρ Z N u b) :
    Good V (w.eligible ρ Z N) w.fixedOld u ∧ b + Delayed.due w.afterHubs u ≤ 3*n := by
  induction d with
  | zero =>
    refine ⟨w.initial_good _ _ _,?_⟩
    simpa using Delayed.due_le w.afterHubs (Delayed.Desk.init w.afterHubs)
  | next a h _ ih =>
    have l := w.lift_cut g s₀ ih.1 a.done
    refine ⟨h.good l,?_⟩
    have e := h.bound l
    have y := ih.2
    omega

theorem run_to (V : w.afterHubs.Resolution) (N : ℕ) :
    ∃ u b, w.Stops ρ Z N u b := by
  induction N with
  | zero => exact ⟨_,_,.zero⟩
  | succ N ih =>
    obtain ⟨u,b,d⟩ := ih
    have v := w.lift_cut g s₀ (w.state_at g s₀ V d).1 d.done
    obtain ⟨u',t,h,_,l⟩ := v.close
    exact ⟨u',_,d.next h l⟩

end

end Look

end NR53.Front
