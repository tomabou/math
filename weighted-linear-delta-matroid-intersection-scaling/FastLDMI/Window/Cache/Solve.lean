import FastLDMI.Window.Cache.Checked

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

/-! # The window scan, stopping before normalization of the new order -/

def sweep (v : Index V) (C : Clerk V K) (z : Trace V) (p : Keys V)
    (w : V → Record V) (g : V → ℕ) (keep : V → Bool) :=
  let y := Notebook.warm v C z p (fun i => (w i).cut)
  let r := y.value.evaluate C p w g keep
  let x := y.value.finish C.now p r.value
  (⟨⟨x.value,r.value⟩,y.cost+r.cost+x.cost+steps [
      .read,.read,.read,.read,.read,.jump,.read,.write,
      .read,.read,.read,.read,.read,.read,.jump,.read,.write,
      .read,.read,.read,.read,.read,.jump,.read,.write,
      .read,.write,.read,.write,.write]⟩ : Result (Sheet V K))

private theorem combine_price {x y z a b c d n κ : ℕ} (l : ℕ)
    (u : x ≤ 350*(n+1)+l+a+unit κ*b) (v : y ≤ 21+7*n+unit κ*c)
    (w : z ≤ unit κ*d) :
    x+y+z+30 ≤ 500*(n+1)+l+a+unit κ*(b+c+d) := by
  rw [mul_add (unit κ),mul_add (unit κ)]; omega

theorem sweep_ok (v : Index V) (o : Booked C z E D κ) (x : Priced D q c)
    (k : ExactKeys p q) (j : M.Facts) (a : Archive E D (C.plan z E) g w)
    (b : Compass C z E D g keep)
    (e : C.sumOpen z ≤ A) (r : Fintype.card V+C.sumWidth z ≤ B) :
    let out := sweep v C z p w g keep
    ∃ s t y, Checkpoint C z E M q c p κ s t y w g keep out.value ∧
      Progress q (Scan.initial D) s A B ∧
      Progress q s t (Fintype.card V) (Fintype.card V+Fintype.card V) ∧
      out.cost ≤ priceOf C z D q κ A B s t (headCut C y keep w) := by
  obtain ⟨s,h,u,m,l⟩ := Notebook.warm_ok v o x k j (fun i => (w i).cut) e r
  obtain ⟨n,P,R,g₀⟩ := h.warm
  have t := g₀.evaluate a b
  obtain ⟨y,z₁,q₁,i₁,d₁,p₁,t₁⟩ := g₀.toFront.finish t.1
  rw [v.length] at l
  refine ⟨s,y,_,⟨⟨n,P,R,g₀⟩,u,z₁,q₁,i₁,d₁,g₀.at_finish z₁ t.1,t.1.latest,?_⟩,m,p₁,?_⟩
  · intro i p x
    simp only [sweep,g₀.eval_cut]
    apply g₀.advanced _ p
    intro e
    exact (by have k := z₁.full g₀.clean.valid e;rw [k] at x;contradiction)
  exact combine_price _ l t.2 t₁

end
end FastLDMI.Gliding
