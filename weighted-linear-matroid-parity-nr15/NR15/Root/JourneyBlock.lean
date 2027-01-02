import NR15.Root.JourneyPort
import NR15.Last.Result

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [DecidableEq F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
  {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}
variable {u : I → ℕ} {A : Grid F} {z : Last.Answer} {m l n t : ℕ}

def sideOf (χ : Axis I Y → Bool) (W : Finset I) (u : I → ℕ) (d : Bool) :=
  (W.filter fun k => χ (unit Y k) = d).image u

structure Reading (K : Matrix (Axis I Y) (Axis I Y) F) (χ : Axis I Y → Bool)
    (W : Finset I) (u : I → ℕ) (A : Grid F) : Prop where
  alt : Alt K
  grade : Graded K χ Bool.not
  inj : Set.InjOn u W
  entry : ∀ i ∈ W, ∀ j ∈ W, χ (unit Y i) = true → χ (unit Y j) = false →
    A (u i) (u j) = K (unit Y i) (unit Y j)

variable (w : Reading K χ W u A)
include w

theorem Reading.block (p : Z ⊆ W) (g : Nonsingular K (namesOf Y Z)) :
    ∃ m, Z.card = 2*m ∧ ∃ (i j : Fin m → ℕ),
      (∀ a, i a ∈ sideOf χ W u true) ∧ (∀ a, j a ∈ sideOf χ W u false) ∧
      Regular (Matrix.of fun a b => A (i a) (j b)) := by
  let f := fun i : ↥Z => unit Y i.val
  have v : Regular (K.submatrix f f) :=
    nonsingular_iff.mp ((Binary.push_iff (names_inj Y)).mpr g)
  obtain ⟨e,s,d⟩ := Binary.arrange (w.grade.sub f) v
  let B := {i : ↥Z // (χ ∘ f) i = true}
  let m := Fintype.card B
  let h : Fin m ≃ B := (Fintype.equivFin B).symm
  let r : Fin m ⊕ Fin m ≃ ↥Z := (Equiv.sumCongr h h).trans e
  have z : Z.card = 2*m := by
    simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,two_mul] using
      Fintype.card_congr r.symm
  let i (a : Fin m) := (r (.inl a)).val
  let j (a : Fin m) := (r (.inr a)).val
  have c (a : Fin m) : χ (unit Y (i a)) = true := s (h a)
  have b (a : Fin m) : χ (unit Y (j a)) = false := d (h a)
  have a₀ (a : Fin m) : i a ∈ W := p (r (.inl a)).property
  have a₁ (a : Fin m) : j a ∈ W := p (r (.inr a)).property
  refine ⟨_,z,u ∘ i,u ∘ j,fun a => mem_image_of_mem _ (mem_filter.mpr ⟨a₀ a,c a⟩),
    fun a => mem_image_of_mem _ (mem_filter.mpr ⟨a₁ a,b a⟩),?_⟩
  have q := (Binary.perm r).mpr v
  have eq : (Matrix.of fun a b => A ((u ∘ i) a) ((u ∘ j) b)) =
      ((K.submatrix f f).submatrix r r).submatrix Sum.inl Sum.inr := by
    ext a e
    exact w.entry _ (a₀ a) _ (a₁ e) (c a) (b e)
  rw [eq]
  exact (Binary.balanced q
    (fun a e => Binary.same_zero w.grade ((c a).trans (c e).symm))
    (fun a e => Binary.same_zero w.grade ((b a).trans (b e).symm))).2.1

end NR15.Root.Board
