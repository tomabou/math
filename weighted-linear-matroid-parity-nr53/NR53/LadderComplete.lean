import NR53.LadderHistory
import NR53.LadderStops

/-! The scheduled scan can always be finished. Every legal trace has at most three transitions per axis across all cuts, including the last unrestricted pass. -/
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
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}

include g s₀

theorem unrestricted (V : w.afterHubs.Resolution) (d : w.Stops ρ Z N u b)
    (l : ∀ i, w.guide.active i → ρ i < N) :
    Good V Set.univ w.fixedOld u := by
  have h := (w.state_at g s₀ V d).1
  exact h.enlarge (Set.subset_univ _) (fun _ _ => Set.mem_univ _)
    (w.final_valid h.frame (w.cut_window s₀ h d.done) l)

theorem scan (l : ∀ i, w.guide.active i → ρ i < N) :
    ∃ u v b t, w.Entire ρ Z N u v b t := by
  obtain ⟨V,_⟩ := visible_resolution w.afterHubs
  obtain ⟨u,b,d⟩ := w.run_to g s₀ V N
  have a := w.unrestricted g s₀ V d l
  obtain ⟨v,t,h,_,e⟩ := a.close
  exact ⟨u,v,b,t,l,d,h,e⟩

theorem scan_good (V : w.afterHubs.Resolution) (d : w.Entire ρ Z N u v b t) :
    Good V Set.univ w.fixedOld v ∧ b+t ≤ 3*n := by
  have a := w.unrestricted g s₀ V d.stops d.last
  refine ⟨d.rest.good a,?_⟩
  have y := d.rest.bound a
  have l := (w.state_at g s₀ V d.stops).2
  omega

theorem scan_closed (V : w.afterHubs.Resolution) (d : w.Entire ρ Z N u v b t) :
    Delayed.Closed V v.M v.L v.order ∧ w.Protects v.L ∧ b+t ≤ 3*n :=
  let h := w.scan_good g s₀ V d
  ⟨h.1.closed d.done,h.1.zone.protect,h.2⟩

end

/-! Every rank really produces a first representative during that rank, with no later mutation of its vector or stamp. -/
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
open Skew.Hubs.Guide
variable (nextLook : Look w.peel.hubs (hopBack x) w.peel.parts)
  (d : w.Entire ρ Z N u v b t)
include g s₀ d

theorem past_book (a : m ≤ N) :
    ∃ A, w.Window ρ m A ∧ Extends A v.L v.order := by
  obtain ⟨V,_⟩ := visible_resolution w.afterHubs
  obtain ⟨z,j,r,h,l,_⟩ := d.stops.earlier a
  have q := (w.state_at g s₀ V h).1
  exact ⟨z.L,w.cut_window s₀ q h.done,w.chain_extends (l.trans d.rest) q.fresh⟩

theorem distinct_repr (a : w.guide.active i) (c : w.guide.active j)
    (h : w.Leader v.L v.order i l) (e : w.Leader v.L v.order j l) (q : ρ i < ρ j) :
    False := by
  obtain ⟨A,p,f⟩ := w.past_book g s₀ d (m:=ρ j) (d.last j c).le
  obtain ⟨k,u,t⟩ := p.represents a q
  obtain ⟨b,z,r⟩ := f _ u
  have m : A.used l := by
    rcases lt_trichotomy (v.order l) (v.order k) with y|y|y
    · exact r _ h.1 y
    · obtain ⟨V,_⟩ := visible_resolution w.afterHubs
      have d' := (w.scan_closed g s₀ V d).1.unique h.1 b y
      rwa [d']
    · have a := h.2.2 k b y
      exact (t (z ▸ a)).elim
  have t := e.2.1
  rw [(f _ m).2.1] at t
  exact (p.possible m t).2.false

end

end Look

end NR53.Front
