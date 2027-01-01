import FastLDMI.Blocking.Slice

/-!
The equivalence B10. On each rectangular link regularity is that of
its alternating off-diagonal block. A two-terminal extension therefore
chooses exactly two positions per layer and is equivalent to a route.
-/

namespace FastLDMI.Blocking.Root.Shape
open LDMI Finset

variable {K : Type} [Field K] {n : ℕ} {s : Shape n} {x : s.Slice} {w : Web K s}
  {u : Duo n} {a : s.Path} {b : Board K s} {z : Move s}

def Fits (K : Type) [Field K] : {n : ℕ} → (s : Shape n) → Web K s → s.Slice → Prop
  | _,.base n,l,x => ∀ i ∈ (base n).top x, l i = true
  | _,.step s _,w,x => s.Fits K w.1 x.1 ∧ Square w.2 (s.top x.1) x.2

def Feasible (K : Type) [Field K] (s : Shape n) (b : Board K s) (x : s.Slice) :=
  s.Fits K b.1 x ∧ Reg b.2 (s.top x)

theorem Fits.count (h : s.Fits K w x) : s.terminals x = (s.top x).card := by
  induction s with
  | base => rfl
  | step s n ih => exact (ih h.1).trans h.2.card

theorem fits_blank (s : Shape n) (w : Web K s) : s.Fits K w s.blank := by
  induction s with
  | base n => simp [Fits]
  | step s n ih =>
    rw [Fits,blank]
    simp only [top_blank]
    exact ⟨ih w.1,by simp [Square,Reg,Null,Supp]⟩

theorem feasible_blank (s : Shape n) (b : Board K s) : s.Feasible K b s.blank := by
  exact ⟨fits_blank _ _,by rw [top_blank]; intro v h i; exact h.1 i (by simp)⟩

theorem Route.ne (h : s.Route K w u a) : u.1 ≠ u.2 := by
  exact (s.flow K w).ne (route_iff.mp ⟨a,h⟩)

theorem Route.fits (h : s.Route K w u a) : s.Fits K w (s.take u a) := by
  induction s with
  | base n =>
    intro i hi
    rcases (show i = u.1 ∨ i = u.2 by simpa [pairSet] using hi) with rfl|rfl
    · exact h.1
    · exact h.2.1
  | step s n ih =>
    rw [Fits,take]
    refine ⟨ih h.1,?_⟩
    rw [top_take]
    exact (square_two (Route.ne h.1) h.ne).mpr h.2

theorem Route.two (h : s.Route K w u a) : s.terminals (s.take u a) = 2 := by
  rw [h.fits.count,top_take]
  exact card_eq_two.mpr ⟨u.1,u.2,h.ne,rfl⟩

theorem Fits.route (h : s.Fits K w x) (two : s.terminals x = 2) :
    ∃ u a, s.Route K w u a ∧ x = s.take u a := by
  obtain ⟨p,q,hpq,e⟩ := card_eq_two.mp (h.count.symm.trans two)
  induction s with
  | base n =>
    refine ⟨(p,q),(),⟨h p ?_,h q ?_,hpq⟩,e⟩
    · rw [e]; simp
    · rw [e]; simp
  | @step m s n ih =>
    obtain ⟨i,j,hij,eq⟩ := card_eq_two.mp ((Fits.count h.1).symm.trans two)
    obtain ⟨v,a,path,f⟩ := ih (w := w.1) (x := x.1) h.1 two i j hij eq
    have rect := h.2
    change x.2 = _ at e
    rw [e,f,top_take] at rect
    refine ⟨(p,q),(a,v),⟨path,(square_two path.ne hpq).mp rect⟩,?_⟩
    exact Prod.ext f e

theorem Can.feasible (sk : Skew b.2) (h : s.Can K b z) :
    s.Feasible K b (s.take z.1 z.2) := by
  refine ⟨h.1.fits,?_⟩
  rw [top_take]
  exact (reg_two sk.alt).mpr h.2

theorem Feasible.can (sk : Skew b.2) (h : s.Feasible K b x) (two : s.terminals x = 2) :
    ∃ z, s.Can K b z ∧ x = s.take z.1 z.2 := by
  obtain ⟨u,a,path,rfl⟩ := h.1.route two
  have ok := h.2
  rw [top_take] at ok
  exact ⟨(u,a),⟨path,(reg_two sk.alt).mp ok⟩,rfl⟩

end FastLDMI.Blocking.Root.Shape
