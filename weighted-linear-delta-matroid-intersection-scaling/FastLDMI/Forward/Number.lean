import FastLDMI.Redo.Main

/-! # Coordinate exchange under the two index tables -/
open Matrix Finset LDMI
namespace FastLDMI.Forward
open MM MM.Schur
noncomputable section
variable {V J K : Type} [Fintype V] [Fintype J] [DecidableEq V] [DecidableEq J] [Field K]
  {n : ℕ} {A B : Matrix V V K} {D : Finset V}

omit [DecidableEq J] [DecidableEq V] in
theorem action (e : J ≃ V) (A : Matrix V V K) (v : V → K) (x : J) :
    mv (A.submatrix e e) (v ∘ e) x = mv A v (e x) :=
  Fintype.sum_equiv e _ _ fun _ => rfl

theorem transport (e : J ≃ V) {E : Finset J} (u : ∀ i, i ∈ E ↔ e i ∈ D)
    (b : Pivot A D B) : Pivot (A.submatrix e e) E (B.submatrix e e) := by
  intro x
  let y := x ∘ e.symm
  have t : x = y ∘ e := by ext; simp [y]
  rw [t]
  have c : mv (A.submatrix e e) (y ∘ e) = mv A y ∘ e := funext (action e A y)
  have l (v w : V → K) : swapOn E (v ∘ e) (w ∘ e) = swapOn D v w ∘ e := by
    ext; simp [swapOn,u]
  rw [c,l,l]
  ext j
  rw [action,b]; rfl

omit [DecidableEq V] [DecidableEq J] in
theorem regular (e : J ≃ V) {E : Finset J} (u : ∀ i, i ∈ E ↔ e i ∈ D)
    (b : Reg A D) : Reg (A.submatrix e e) E := by
  rintro v ⟨p,q⟩ i
  let x := v ∘ e.symm
  have j : v = x ∘ e := by ext; simp [x]
  rw [j] at q ⊢
  refine b x ⟨?_,?_⟩ (e i)
  · intro a h
    exact p (e.symm a) (fun m => h (by simpa using (u _).mp m))
  intro a h
  have c := q (e.symm a) ((u _).mpr (by simpa using h))
  rwa [action,e.apply_symm_apply] at c

omit [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J] in
theorem alternating (p : J → V) (b : Alt A) : Alt (A.submatrix p p) :=
  ⟨fun _ => b.diag _,fun _ _ => b.skew _ _⟩

def indices (e : V ≃ Fin n) (D : Finset V) : Flags n :=
  fun i => decide (e.symm i ∈ D)

omit [Fintype V] in
@[simp] theorem selected (e : V ≃ Fin n) (D : Finset V) (i : Fin n) :
    i ∈ mask (indices e D) ↔ e.symm i ∈ D := by simp [indices]

omit [Fintype V] in
theorem selected_card (e : V ≃ Fin n) (D : Finset V) : (mask (indices e D)).card = D.card := by
  have j : mask (indices e D) = D.image e := by
    ext i
    rw [selected]
    constructor
    · exact fun t => mem_image.mpr ⟨_,t,e.apply_symm_apply _⟩
    intro t
    obtain ⟨x,t,rfl⟩ := mem_image.mp t; simpa
  rw [j,card_image_of_injective _ e.injective]

theorem conclude (e : V ≃ Fin n) {z : Bool × Sq K n} (t : Alt A) (h : Reg A D)
    (f : PivotResult (A.submatrix e.symm e.symm) (indices e D) z) :
    Alt (z.2.submatrix e e) ∧ Pivot A D (z.2.submatrix e e) := by
  have a := f.regular.mpr (regular e.symm (selected e D) h)
  refine ⟨alternating e (f.alternating (alternating e.symm t) a),?_⟩
  have z := transport e (E:=D) (fun i => by simp [indices]) (f.swap a)
  simpa [Matrix.submatrix_submatrix] using z

end
end FastLDMI.Forward
