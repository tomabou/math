import NR53.Exceptional

/-! Choose a regular formal point whose nonzero tests are maximal.
Only the set of true tests needs to be finite. No maximization over
field entries is performed by the algorithm. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Filter Finset
variable {F I U : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]

structure Family (F I U : Type) [Field F] [Fintype I] where
  B : Matrix I I F
  c : I → F
  J : U → Matrix I I F
  form : Alt B
  dir : ∀ i, Simple (J i)

namespace Family
variable (D : Family F I U)

def part (t : U → F) (s : Finset U) := ∑ i ∈ s, t i • D.J i
def L (t : U → F) := D.part t univ
def pass (t : U → F) := M D.B (D.L t)
def formAt (t : U → F) := P D.B (D.L t)
def out (t : U → F) := w D.B (D.L t) D.c
def row (t : U → F) := y D.B (D.L t) D.c
def Firm (t : U → F) := ∀ s, Good D.B (D.part t s)
def pair (P : Matrix I I F) (v : I → F) (i j : U) :=
  (D.J i *ᵥ v) ⬝ᵥ P *ᵥ (D.J j *ᵥ v)

def read (P : Matrix I I F) (v : I → F) : I ⊕ (U × U) → F :=
  Sum.elim v (fun e => D.pair P v e.1 e.2)
def live (t : U → F) : Set (I ⊕ U × U) :=
  {i | D.read (D.formAt t) (D.row t) i ≠ 0}
def Generic (t : U → F) :=
  D.Firm t ∧ ∀ u, D.Firm u → D.live t ⊆ D.live u → D.live u ⊆ D.live t

omit [DecidableEq I] [Fintype U] in
theorem part_move [DecidableEq U] (t : U → F) (s : Finset U) (j : U) (b : F) :
    D.part (t+Pi.single j b) s = D.part t s + if j ∈ s then b • D.J j else 0 := by
  simp only [part,Pi.add_apply,add_smul,sum_add_distrib]
  simp [Pi.single_apply,ite_smul]

omit [Fintype U] in
theorem firm_zero : D.Firm 0 := by
  intro s
  simpa [part] using init D.form

theorem exists_generic : ∃ t, D.Generic t := by
  let H := D.live '' {t | D.Firm t}
  have h : H.Finite := Set.toFinite _
  obtain ⟨S,⟨t,a,rfl⟩,b⟩ := h.exists_maximal ⟨_,0,D.firm_zero,rfl⟩
  exact ⟨t,a,fun u q e => b (y := D.live u) ⟨u,q,rfl⟩ e⟩

variable {D} {t : U → F}
theorem Firm.good (h : D.Firm t) : Good D.B (D.L t) := h univ
theorem Generic.good (h : D.Generic t) : Good D.B (D.L t) := h.1.good

theorem Firm.vary [DecidableEq U] (h : D.Firm t) (j : U) (b : F) :
    ∀ᶠ a in cofinite, D.Firm (t+Pi.single j (a/(1+a*b))) := by
  unfold Firm
  apply eventually_all.mpr
  intro s
  by_cases p : j ∈ s
  · simpa only [part_move,ite_eq_left p] using almost_regular (h s) (D.dir j) b
  · exact Eventually.of_forall fun _ => by rw [part_move,ite_eq_right p,add_zero]; exact h s

omit [DecidableEq I] [Fintype U] in
theorem poly_read (D : Family F I U) (P Q : Matrix I I F)
    (u v : I → F) (e : I ⊕ U × U) :
    Poly (fun a => D.read (P+a • Q) (u+a • v) e) := by
  have c (A : Matrix I I F) (i j) : Poly (fun _ : F => A i j) := Poly.const _
  have p (i j) : Poly (fun a : F => (P+a • Q) i j) := Poly.affine _ _
  have z (i) : Poly (fun a : F => (u+a • v) i) := Poly.affine _ _
  rcases e with i|⟨i,j⟩
  · exact z i
  · exact Poly.dot (Poly.act (c (D.J i)) z) (Poly.act p (Poly.act (c (D.J j)) z))

end Family
end NR53.Skew
