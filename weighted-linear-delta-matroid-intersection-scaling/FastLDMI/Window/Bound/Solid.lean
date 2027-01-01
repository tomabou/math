import FastLDMI.Window.Bound.Trace

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Bound
open Cost
variable {X : Sheet V K} {E₁ : Data V K} {z₁ : Trace V} {w₁ : V → Record V} {q₁ : V → ℤ}

variable (a₀ : Before C z E D g w) (x₀ : Checkpoint C z E M q c p κ s t y w g keep X)
  (a₁ : After D t X g m q E₁ z₁ w₁ q₁)

namespace After

include a₁

theorem stamp (j : V) : z₁.stamp j = schedule t g m (some j) := by
  obtain ⟨_,_,u⟩ := a₁.result.named
  rw [u]; rfl

theorem active (x : t.Closed M) (i : V) :
    z₁.on i ↔ 0 < t.stamp i := by
  rw [Trace.on,a₁.stamp]
  exact ((schedule_ok x a₁.bound).live (some i)).symm

theorem changed (x : t.Closed M) (i : V) (k : t.mode i = .full)
    (h : D.c i = 0) : i ∈ solid E₁ z₁ := by
  apply mem_solid.mpr
  obtain ⟨j,u,n⟩ := a₁.partners i k h
  by_cases b : t.tag i = i
  · have l := (State.has_tag u).1.trans k
    have r : t.tag j ≠ j := by rw [u,b];exact Ne.symm n
    exact ⟨j,(a₁.group _ _).mpr u,(a₁.active x _).mpr (x.ready (Or.inr ⟨l,r⟩)),
      by rw [a₁.stationary _ l];exact r⟩
  exact ⟨i,rfl,(a₁.active x _).mpr (x.ready (Or.inr ⟨k,b⟩)),
    by rw [a₁.stationary _ k];exact b⟩

end After

include x₀

theorem carry (h : i ∈ fixed C z E s) :
    Protected D t i ∧ 0 < s.stamp i ∧ y.marks.slot i = z.stamp i := by
  obtain ⟨n,P,R,e⟩ := x₀.prior
  obtain ⟨l,r,u⟩ := mem_fixed.mp h
  obtain ⟨a,b,c⟩ := (e.retained i l (e.all _ l) r).resolve_right u
  exact ⟨a.advance e.clean.valid x₀.final,b,c⟩

include a₀

theorem durable (h : i ∈ solid E z) : s.mode i = .full := by
  obtain ⟨n,P,R,e⟩ := x₀.prior
  obtain ⟨j,a,b,c⟩ := mem_solid.mp h
  have k : C.burst j = false := Bool.eq_false_iff.mpr fun x => c (a₀.pin j b x)
  have y : D.hub j ≠ j := by rw [(e.book.protect _ k).1]; exact c
  obtain ⟨p,_,_⟩ := (e.retained j b (e.all j b) k).resolve_right fun x => c x.1
  have r : D.hub i = D.hub j := by
    rw [(e.book.protect _ ((e.book.same a.symm).trans k)).1,(e.book.protect _ k).1,a]
  exact (State.has_tag (e.clean.valid.star_tag r)).1.trans
    (p.1.resolve_left fun x => y x.2).1

include a₁

theorem solid_mono : solid E z ⊆ solid E₁ z₁ := by
  intro i m
  obtain ⟨n,P,R,e⟩ := x₀.prior
  obtain ⟨j,a,b,c⟩ := mem_solid.mp m
  have k : C.burst j = false := Bool.eq_false_iff.mpr fun x => c (a₀.pin j b x)
  have p := carry x₀ (i := j) (mem_fixed.mpr ⟨b,k,fun x => c x.1⟩)
  have r : D.hub i = D.hub j := by
    rw [(e.book.protect _ ((e.book.same a.symm).trans k)).1,(e.book.protect _ k).1,a]
  have l := x₀.final.full e.clean.valid (durable a₀ x₀ m)
  have o := x₀.context.valid.star_tag r.symm
  have f := (State.has_tag o).1.trans l
  apply mem_solid.mpr
  refine ⟨j,(a₁.group _ _).mpr o,(a₁.active x₀.closed _).mpr (x₀.final.persists.grow p.2.1),?_⟩
  rw [a₁.stationary _ f]
  exact p.1.1.ne x₀.context.valid.shape

end Bound

end
end FastLDMI.Gliding
