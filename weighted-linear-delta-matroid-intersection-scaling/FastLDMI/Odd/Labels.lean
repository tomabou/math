import FastLDMI.Odd.Trial

/-!
# Relating packed array indices to mathematical axes

The equivalence is used only by the proof. The chain algorithm
consumes the actual tables. Their axes can encode a disjoint sum
of physical and auxiliary coordinates.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur
open scoped Matrix
noncomputable section

variable {K V U : Type} [Field K] [Fintype V] [DecidableEq V]
  {A : Matrix V V K} {z x : V → K} {a : K} {J : Finset V} {r : V}
variable {n p : ℕ} {P : Problem K n p} {j : Fin p} {e : V ≃ Fin n} {f : V → K}
  {Y : Rect K p n}

structure Labels (P : Problem K n p) (j : Fin p) (e : V ≃ Fin n)
    (A : Matrix V V K) (J : Finset V) (f : V → K) : Prop where
  matrix : P.matrix.submatrix e e = A
  subset : ∀ i, e i ∈ mask (P.sets j) ↔ i ∈ J
  row : P.rows j ∘ e = f

namespace Labels
variable (l : Labels P j e A J f)
include l

omit [Fintype V] [DecidableEq V] in
theorem alt (h : Alt A) : Alt P.matrix := by
  rw [← l.matrix] at h
  constructor
  · intro i; obtain ⟨i,rfl⟩ := e.surjective i; exact h.diag _
  · intro i k; obtain ⟨i,rfl⟩ := e.surjective i; obtain ⟨k,rfl⟩ := e.surjective k
    exact h.skew _ _

omit [DecidableEq V] in
theorem prod (v : Fin n → K) (i : V) : (A *ᵥ (v ∘ e)) i = (P.matrix *ᵥ v) (e i) := by
  rw [← l.matrix]
  exact comp_equiv_dotProduct_comp_equiv (P.matrix (e i)) v e

omit [DecidableEq V] in
theorem border (v : Fin n → K) (a : K) :
    Border P.matrix (mask (P.sets j)) (P.rows j) v a ↔ Border A J f (v ∘ e) a := by
  rw [← l.row]
  constructor
  · intro y
    refine ⟨fun i g => y.supp _ (mt (l.subset i).mp g),fun i t => ?_,?_⟩
    · rw [l.prod]; exact y.eq _ ((l.subset _).mpr t)
    · rw [comp_equiv_dotProduct_comp_equiv]; exact y.last
  · intro y
    constructor
    · intro i g
      obtain ⟨i,rfl⟩ := e.surjective i
      exact y.supp i (mt (l.subset _).mpr g)
    · intro i t
      obtain ⟨i,rfl⟩ := e.surjective i
      rw [← l.prod]
      exact y.eq _ ((l.subset _).mp t)
    · simpa only [comp_equiv_dotProduct_comp_equiv] using y.last

theorem line (h : BorderedLine A J f) :
    BorderedLine P.matrix (mask (P.sets j)) (P.rows j) := by
  obtain ⟨z,a,b,n,t⟩ := h
  have x : z ∘ e.symm ∘ e = z := by ext; simp
  refine ⟨z ∘ e.symm,a,(l.border ..).mpr ?_,n.imp (fun g o => g (funext fun i => by simpa using congrFun o (e i))) id,fun v d y => ?_⟩
  · rw [Function.comp_assoc,x]; exact b
  · obtain ⟨c,r,s⟩ := t _ _ ((l.border ..).mp y)
    refine ⟨c,funext fun i => ?_,s⟩
    simpa using congrFun r (e.symm i)

theorem gives (h : P.Gives Y) :
    ∃ z a, Border A J f z a ∧ (z ≠ 0 ∨ a ≠ 0) ∧
      Y j ∘ e = response A J f z a := by
  obtain ⟨v,a,b,n,y⟩ := h j
  refine ⟨_,_,(l.border ..).mp b,n.imp (fun g o => g (funext fun i => by simpa using congrFun o (e.symm i))) id,?_⟩
  · ext i
    rw [y,Function.comp_apply,response,response,l.prod,← l.row]
    simp only [l.subset,Function.comp_apply]

end Labels
end
end FastLDMI.Odd
