import NR53.PrintSample
import NR53.PrintJoint
import NR53.BranchOpen
import NR53.TrueDepth

/-! Only the entries within the recorded branch are read. Other rows of the same plate may belong to independent branches. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Reader
open Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

def wall (d : Plate F n) (L : Set (Fin n)) := (matrixForm d.alt).pull (Wedge.mask F L)

def vector (j : Fin n) (d : Plate F n) (L : Set (Fin n)) (i : Fin n) :=
  if i ∈ L then d.scalar i + axis F i j else 0

theorem wall_at (g : i ∈ L) (m : k ∈ L) :
    (wall d L).val (axis F i) (axis F k) = d.K i k := by
  change (matrixForm d.alt).val (Wedge.mask F L (axis F i)) (Wedge.mask F L (axis F k)) = _
  rw [mask_axis,mask_axis,ite_eq_left g,ite_eq_left m,matrix_at]

theorem wall_miss (u : i ∉ L) : (wall d L).val (axis F i) = 0 := by
  apply LinearMap.ext
  intro x
  change (matrixForm d.alt).val (Wedge.mask F L (axis F i)) _ = _
  rw [mask_axis,ite_eq_right u,map_zero]
  rfl

theorem wall_law (m : d.Inside s j L P) : Legal d.price s (wall d L) := by
  intro i k h
  by_cases a : i ∈ L
  · by_cases b : k ∈ L
    · rw [wall_at a b] at h
      exact m.legal _ a _ b h
    · rw [Form.skew,wall_miss b,LinearMap.zero_apply,neg_zero] at h
      contradiction
  · rw [wall_miss a,LinearMap.zero_apply] at h
    contradiction

theorem pinned (m : d.Inside s j L P) (g : j ∈ L) : vector j d L j = 1 := by
  simp [vector,g,m.pinned,axis]

theorem approved (m : d.Inside s j L P) : Allowed d.price s j (vector j d L) := by
  intro i h
  by_cases a : j = i
  · rw [a];exact ⟨le_rfl,rfl⟩
  by_cases e : i ∈ L
  · apply m.price i e
    simpa [vector,e,axis,a] using h
  simp [vector,e] at h

theorem lift_eq (g : i ∈ L) :
    rebase j (vector j d L) (axis F i) = d.lift j (axis F i) := by
  simp [rebase_axis,Plate.axis_at,offset,vector,g]

/-! The cost of a physical leaf is read by undoing recorded stretches. A positive level preserves both that leaf price and the height invariant on each child. -/
def Past (h : Fin n → Pile F) (π p : Fin n → ℤ) (j : Fin n) (L : Set (Fin n)) :=
  ∀ i ∈ L, TrueDepth (h i) ∧ π i = originalPrice i j (p i) (h i)

theorem Past.previous (q : Past h π p j L) (m : d.Points h L)
    (u : d.Inside s j L P) (l : ∀ i ∈ L, (h i).1 = t)
    (v : ∀ i ∈ L, p i = stretch d.price j t i)
    (w : k ∈ centers d.pin L) : Past d.old π d.price k (d.cell k) := by
  intro i a
  have g := u.subset k w a
  have r := m.from_old i g
  have z : Pile.Same (Pile.pop (h i)) (d.old i) :=
    ⟨r.len.symm,r.height.symm,fun _ f => (r.cells _ (by rwa [r.height])).symm⟩
  refine ⟨((q i g).1.below.pop (m.exists_at i g)).same z,?_⟩
  rw [(q i g).2,original_eq i k _ r,original_pop i j k _ (m.exists_at i g)
    ((m.head i g).trans (congrArg Fin.val a)),l i g,v i g]
  have e : stretch d.price j t i + adjust i.val j.val t = d.price i := by
    by_cases b : i = j
    · simp [b,stretch,adjust]
    simp [stretch,adjust,show i.val ≠ j.val from fun v => b (Fin.ext v),Ne.symm b]
  rw [e]

theorem Past.leaf (q : Past h π p j L) (u : ∀ i ∈ L, (h i).1 = 0) :
    ∀ i ∈ L, π i = p i := by
  intro i m
  have a := (q i m).1
  exact (q i m).2.trans (original_base a (a.head.mp (u i m)) _ _ _)

end NR53.Phys.Reader
