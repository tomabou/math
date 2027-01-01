import FastLDMI.Gale.Power

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b w x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}

open Scan Arms.ScanView
variable {D : Data V K} {T : State V K} {M : Model D} {r v : V → K}

/-- Away from the designated hub no two different arms share a hub.
An unused singleton is harmless. -/
def Simple (h : V → V) (p : V) :=
  ∀ i j, h i ≠ p → h i ≠ i → h j ≠ j → h i = h j → i = j

variable {p : V} {a₀ : Proper D}
theorem rose {m : V} (w : T.Closed a₀.model) (y : D.hub m ≠ m)
    (r : sees D.hub D.B univ D.c (Star.unitVec K m)) : T.mode m = .full := by
  have e := (w.detects_iff a₀ _).mpr ((sees_iff a₀.fix).mp r)
  obtain ⟨i,n,g⟩ := e
  have l : T.tag m = T.tag i := by
    by_contra k
    have p : m ≠ i := fun e => k (e ▸ rfl)
    have u : m ≠ T.side i := fun e => k (e.symm ▸ w.valid.local_col n)
    simp [State.readout,p,u] at g
  rcases w.valid.eligible n with ⟨e,u⟩|⟨e,_⟩
  · have a : m ≠ i := fun p => y (p ▸ u)
    simp [State.readout,w.valid.shape.unmoved (show T.mode i ≠ .full by rw [e];decide),a] at g
  exact (State.has_tag l).1.trans e

theorem fine (w : T.Closed a₀.model) (l : Simple D.hub p)
    (b : ∀ i, D.hub i = p → T.mode i = .full) : Fine D T := by
  refine ⟨a₀.fix,?_⟩
  intro i j q m n
  have g := mem_site.mp n
  have t := w.valid.shape.alone ((mode_eq g m).trans q)
  rw [g] at t
  by_cases f : D.hub j = j
  · exact Or.inr (f.symm.trans t.symm)
  have k := (w.valid.shape.pin q).1
  rw [(mem_roots.mp m).1] at k
  exact Or.inl (l i j (fun e => by have := b _ e;rw [q] at this;contradiction) k.symm f t).symm

theorem bloom (w : T.Closed a₀.model) (l : Simple D.hub p)
    (v : ∃ i, D.hub i = p ∧ i ≠ p ∧ sees D.hub D.B univ D.c (Star.unitVec K i)) :
    Fine D T ∧ ∀ i, D.hub i = p → T.mode i = .full := by
  obtain ⟨i,n,u,e⟩ := v
  have c (j) (f : D.hub j = p) : T.mode j = .full :=
    (State.has_tag (w.valid.star_tag (f.trans n.symm))).1.trans
      (rose w (by rw [n];exact u.symm) e)
  exact ⟨fine w l c,c⟩


end
end FastLDMI.Gale
