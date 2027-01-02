import NR15.Root.JourneyBlock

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

def chosenUnits (W : Finset I) (u : I → ℕ) (z : Last.Answer) (m : ℕ) :=
  W.filter fun i => ∃ k < m, z.1.2 k = u i ∨ z.2 k = u i

@[simp] theorem chosen_start : chosenUnits W u z 0 = ∅ := by
  simp [chosenUnits]

theorem chosen_mono (e : m ≤ n) : chosenUnits W u z m ⊆ chosenUnits W u z n := by
  intro i h
  obtain ⟨a,k,p,q⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨a,k,p.trans_le e,q⟩

theorem chosen_sub : chosenUnits W u z m ⊆ W := filter_subset _ _

variable (w : Reading K χ W u A)
    (v : Last.Correct A (sideOf χ W u true) (sideOf χ W u false) t z)
include w v

theorem Reading.selected (m₀ : m ≤ z.1.1) :
    Nonsingular K (namesOf Y (chosenUnits W u z m)) ∧ (chosenUnits W u z m).card = 2*m := by
  obtain ⟨L,T,l,r,p,q⟩ := v.sets
  have sx (a : Fin m) := mem_image.mp (l (p.get (a.isLt.trans_le m₀)))
  have sy (a : Fin m) := mem_image.mp (r (q.get (a.isLt.trans_le m₀)))
  choose x i u₀ using sx
  choose y j u₁ using sy
  have ix (a) := (mem_filter.mp (i a)).1
  have iy (a) := (mem_filter.mp (j a)).1
  have cx (a) := (mem_filter.mp (i a)).2
  have cy (a) := (mem_filter.mp (j a)).2
  let f : Fin m ⊕ Fin m → I := Sum.elim y x
  have d : univ.image f = chosenUnits W u z m := by
    ext b
    simp only [mem_image,mem_univ,true_and,chosenUnits,mem_filter]
    constructor
    · rintro ⟨a|a,rfl⟩
      · exact ⟨iy a,_,a.isLt,Or.inr (u₁ a).symm⟩
      exact ⟨ix a,_,a.isLt,Or.inl (u₀ a).symm⟩
    rintro ⟨h,k,t,e|e⟩
    · exact ⟨.inr ⟨k,t⟩,w.inj (ix _) h ((u₀ _).trans e)⟩
    exact ⟨.inl ⟨k,t⟩,w.inj (iy _) h ((u₁ _).trans e)⟩
  let B := K.submatrix (unit Y) (unit Y)
  have e : (B.submatrix f f).submatrix Sum.inr Sum.inl = Last.pivot A m z.1.2 z.2 := by
    ext a b
    change K (unit Y (x a)) (unit Y (y b)) = A (z.1.2 a.val) (z.2 b.val)
    rw [← show u (x a) = _ from u₀ a,← show u (y b) = _ from u₁ b]
    exact (w.entry _ (ix a) _ (iy b) (cx a) (cy b)).symm
  have reg : Regular (B.submatrix f f) := by
    rw [Half.regular rfl (Binary.restricted (Binary.restricted w.alt _) f)
      (fun a b => Binary.same_zero w.grade ((cx a).trans (cx b).symm)),e]
    exact v.good m m₀
  rw [range_regular,show Set.range f = (univ.image f : Set I) by ext; simp] at reg
  rw [← d,namesOf,← Binary.push_iff (names_inj _),card_image_of_injective _ reg.1]
  exact ⟨reg.2,by simp [two_mul]⟩

end NR15.Root.Board
