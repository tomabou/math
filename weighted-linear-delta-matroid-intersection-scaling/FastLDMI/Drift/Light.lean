import FastLDMI.Drift.Project

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Drift
open Star Polar Global.Finder Even
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g z x r : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d u : Finset V} {l m n : ℕ}
    {w : Heavy.Problem s B f h q a}


include w
theorem broken (e : s.Allowed d) (m : i ∈ d) :
    Arms.Broken (s.pair B) (d.disjSum d) := by
  refine ⟨⟨fun j => w.alt.diag _,fun j k => w.alt.skew _ _⟩,
    by rw [card_disjSum];omega,?_⟩
  intro b
  rw [w.strict _ e b] at m
  simp at m

theorem light (c : ℤ) (v : used s B f (shade q c g) i l) : used s B f g i l := by
  obtain ⟨d,m,e,y,x⟩ := v
  refine ⟨d,m,e,?_,x⟩
  exact reflect (q:=q ∘ pointer s.hub) (z:=g ∘ pointer s.hub) (a:=a) (broken (w:=w) e m)
    (fun _ => w.row _) (fun _ _ => w.matrix _ _) c y

theorem update (b : s.hub i = h) (y : i ≠ h) (g : V → K) (c : K) :
    G s B h (Function.update g i c) l ↔ G s B h g l := by
  apply shift w.fixed w.heavy
  · rw [Function.update_of_ne y.symm]
  intro j k
  exact Function.update_of_ne (by rintro rfl;exact outside.mp k b) _ _


end
end FastLDMI.Drift
