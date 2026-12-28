import GMP

/-!
# Two independent augmentations

All edges are spokes about vertex zero. The first two labels use the
middle leaves in the groups 1 to 4 and 5 to 8. In each group we can
replace that label by two others. Prove the mask forced by the main
theorem without evaluating the large tables of the fast procedure.
-/

namespace GMP.TwoGains

open Finset Instance

def data : Array ℕ := #[0,2,0,3, 0,6,0,7, 0,1,0,2, 0,3,0,4, 0,5,0,6, 0,7,0,8]
def G := Endpoints.graph (by decide : Endpoints.Valid 9 6 data)
def win : Finset (Fin 6) := {2,3,4,5}

theorem initial : (Greedy.run (9,data)).1 = #[true,true,false,false,false,false] := by
  decide +kernel

/-- Each selected occurrence has its own leaf. -/
theorem feasible : G.Feasible win := by
  have leaf : ∀ e f : Fin 6 × Bool, e.1 ∈ win → f.1 ∈ win →
      G.endsAt f (G.edge e).2 = if f = e then 1 else 0 := by decide
  intro S h ne
  obtain ⟨e,he⟩ := ne
  refine ⟨(G.edge e).2,?_⟩
  have eq (f) (hf : f ∈ S) := leaf e f (mem_positions.mp (h he)) (mem_positions.mp (h hf))
  rw [degree,sum_congr rfl eq]
  simp [he]

/-- Either middle label excludes the two labels competing with it. -/
theorem forced {T : Finset (Fin 6)} (h : G.Maximum T) : T = win := by
  have no (a b : Fin 6) (i j : Bool) (different : a ≠ b)
      (same : G.edge (a,i) = G.edge (b,j)) (ha : a ∈ T) (hb : b ∈ T) : False := by
    have eq : G.incidence (a,i) = G.incidence (b,j) := by
      funext v
      simp only [incidence,endsAt,same]
    have bad := (G.independent_of_forest h.1).injOn
      (mem_positions.mpr ha) (mem_positions.mpr hb) eq
    exact different (congrArg Prod.fst bad)
  have size : win.card ≤ T.card := h.2 win feasible
  have enough : ∀ S : Finset (Fin 6), win.card ≤ S.card →
      (0 ∈ S → 2 ∉ S) → (0 ∈ S → 3 ∉ S) →
      (1 ∈ S → 4 ∉ S) → (1 ∈ S → 5 ∉ S) → S = win := by decide
  exact enough T size (no 0 2 false true (by decide) rfl) (no 0 3 true false (by decide) rfl)
    (no 1 4 false true (by decide) rfl) (no 1 5 true false (by decide) rfl)

private theorem readback {m : ℕ} {a : Array Bool} (h : a.size = m) :
    mask (decode m a) = a := by
  refine Array.ext (by simp [h]) ?_
  intro i _ hi
  simp [mask,Array.getElem?_eq_getElem hi]

/-- The same program meets the scalar bound on all graphs and returns
this specific array on the nine-vertex input. -/
theorem output :
    ∃ (p : GraphicCode) (C : ℝ), 0 ≤ C ∧
      (∀ n m (H : Instance (Fin n) (Fin m)), Meets C H (Execution.erase (p.eval (encode H)))) ∧
      (p.eval (9,data)).1 = #[false,false,true,true,true,true] := by
  obtain ⟨p,C,cost,spec⟩ := main_iff.mp GMP.main
  have law (n m : ℕ) (H : Instance (Fin n) (Fin m)) :
      Meets C H (Execution.erase (p.eval (encode H))) := by
    obtain ⟨_,⟨rfl,len,ok,price⟩,_⟩ := spec n m H
    exact ⟨len,ok,price⟩
  refine ⟨p,C,cost,law,?_⟩
  have h := law 9 6 G
  rw [show encode G = (9,data) from Endpoints.roundtrip _] at h
  exact (readback h.1).symm.trans ((congrArg mask (forced h.2.1)).trans (by decide))

#print axioms initial
#print axioms output

end GMP.TwoGains
