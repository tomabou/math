module

public import Delta.Root

/-! Data read before the arithmetic part of a trial, and construction of
the three root matrices from the actual matrix and label cells. -/
@[expose] public section

namespace Delta
open Matrix Polynomial View Sum
open scoped symmDiff
noncomputable section

structure Board (E : Type*) where
  S : Finset E
  T : Finset E
  w : E → ℤ

variable {E F W : Type*} [Field F]

def Input.board (I : Input E F) : Board E := ⟨I.S, I.T, I.w⟩

def Board.rho (q : Board E) (i : E) := (q.w i).natAbs
def Board.neg [Fintype E] (q : Board E) := Finset.univ.filter fun e => q.w e < 0
def Board.size [Fintype E] (q : Board E) := Fintype.card E + mass q.rho

structure Loaded (Γ : View W F) (I : W → Input E F) (α : W → E → F) (q : Board E) : Prop where
  same : ∀ w, Γ.live w → (I w).board = q
  left : Γ.Mat fun w => (I w).A
  right : Γ.Mat fun w => (I w).B
  data : ∀ i, Γ.Has fun w => α w i

variable {Γ Δ : View W F} {I : W → Input E F} {α : W → E → F} {q : Board E} {r : Rate}

theorem Loaded.mono (h : Loaded Γ I α q) (d : Γ ≤ Δ) : Loaded Δ I α q :=
  ⟨fun w hw => h.same w (d.1 w hw), h.left.mono d, h.right.mono d, fun i => (h.data i).mono d⟩

variable [DecidableEq E]

theorem View.unit (Γ : View W F) (i j : E) :
    Γ.Has fun _ => (1 : Matrix E E F) i j := by
  by_cases h : i = j
  · subst j; exact Γ.one.congr fun _ _ => by simp
  · exact Γ.zero.congr fun _ _ => by simp [h]

theorem View.Mat.twist {A : W → Matrix E E F} (ha : Γ.Mat A) {S : W → Finset E}
    {U : Finset E} (h : ∀ w, Γ.live w → S w = U) :
    (Γ.Mat fun w => side (A w) (S w)) ∧ (Γ.Mat fun w => mate (A w) (S w)) := by
  constructor <;> intro i j <;> by_cases hi : i ∈ U
  · exact (Γ.unit i j).congr fun w hw => by simp [side,h w hw,hi]
  · exact (ha i j).congr fun w hw => by simp [side,h w hw,hi]
  · exact (ha i j).congr fun w hw => by simp [mate,h w hw,hi]
  · exact (Γ.unit i j).congr fun w hw => by simp [mate,h w hw,hi]

omit [DecidableEq E] in
theorem View.Mat.diag {A B : W → Matrix E E F} (ha : Γ.Mat A) (hb : Γ.Mat B) :
    Γ.Mat fun w => fromBlocks (A w) (0 : Matrix E E F) 0 (B w) := by
  rintro (i|i) (j|j)
  · exact ha _ _
  · exact Γ.zero
  · exact Γ.zero
  · exact hb _ _

variable [Fintype E]

theorem Loaded.pair (h : Loaded Γ I α q) :
    (Γ.Mat fun w => (I w).high) ∧ (Γ.Mat fun w => (I w).lowRows) := by
  have hl := h.left.twist (S := fun w => (I w).decode (I w).S)
    (U := q.S ∆ q.neg) (fun w hw => by rw [← h.same w hw]; rfl)
  have hr := h.right.twist (S := fun w => (I w).decode (I w).T)
    (U := q.T ∆ q.neg) (fun w hw => by rw [← h.same w hw]; rfl)
  exact ⟨hl.1.diag hr.1, hl.2.diag hr.2⟩

theorem Loaded.graph (h : Loaded Γ I α q) :
    BuildP r Γ (Fintype.card (Pair E) * Fintype.card (Pair E) * 1) fun w => (I w).graph := by
  have hm : BuildMat r Γ (Fintype.card (Pair E) * Fintype.card (Pair E) * 1)
      fun w => -(I w).lowRows := by
    apply matrix
    intro i j
    exact (Γ.zero.minus (h.pair.2 i j)).congr fun _ _ => by simp
  refine hm.post fun Δ _ hh => (Δ.pone.cols hh.const).congr ?_
  intro w _
  ext i (j|j) : 1 <;> simp [Input.graph]

omit [DecidableEq E] [Fintype E] in
theorem Loaded.term (h : Loaded Γ I α q) (i : E) (k : ℕ) :
    Γ.Has fun w => ((I w).mono (α w) i).coeff k := by
  have ht (w) (hw : Γ.live w) :
      ((I w).mono (α w) i).coeff k = if k = q.rho i then α w i else 0 := by
    rw [← h.same w hw]
    simp [Input.mono,coeff_X_pow,Input.board,Board.rho,Input.rho]
    rfl
  by_cases hk : k = q.rho i
  · exact (h.data i).congr fun w hw => by rw [ht w hw,ite_eq_left hk]
  · exact Γ.zero.congr fun w hw => by simp [ht w hw,hk]

omit [Fintype E] in
theorem Loaded.bound (h : Loaded Γ I α q) (w) (hw : Γ.live w) :
    Bound ((I w).no (α w)) 0 (initialShift q.rho) := by
  rw [← h.same w hw]
  exact (I w).no_bound _

theorem Loaded.no (h : Loaded Γ I α q) :
    BuildP r Γ (Fintype.card (Pair E) * (mass (initialShift q.rho) + Fintype.card (Wide E)) * 1)
      fun w => (I w).no (α w) := by
  refine buildBounded h.bound ?_
  rintro (i|i) (j|j) k _
  · by_cases hj : inr i = j
    · exact (h.term i k).build.congr fun w _ => by simp [Input.no,cross,← hj]
    · exact Γ.zero.build.congr fun w _ => by simp [Input.no,cross,hj]
  · exact Γ.zero.build.congr fun w _ => by simp [Input.no]
  · by_cases hj : inl i = j
    · exact (Γ.zero.minus (h.term i k)).congr fun w _ => by simp [Input.no,cross,← hj]
    · exact Γ.zero.build.congr fun w _ => by simp [Input.no,cross,hj]
  · exact Γ.zero.build.congr fun w _ => by simp [Input.no]

end
end Delta
