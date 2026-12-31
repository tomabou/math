import NR53.PetrelKeysIndex
import NR53.Extension

/-! Split the returned labels into original pair IDs and virtual choices without any machine-level copying. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Mark
open Finset Ordinary Wedge Wedge.Recover Substitute.Pool Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {m n i j r : ℕ} {l v : Answer} {b : Mem Bool} {u : Mem ℕ}
  {e : ↥(chosen r l.2) → Fin n} {x : Fin n}
variable {S : Selection r} {a : Layout m S n} {d : Addr}
  {j₀ i₀ : Fin n} {k : Fin m} {root : Fin n → Fin n}
  {π : Fin n → ℤ} {U : Set (Fin n)}
open scoped Classical
variable {Z : List (Fin n)} {J : Selection (m+n)}
open Extra

theorem parts (J : Selection (m+n)) :
    J.card = (front m n J).card + (back m n J).card :=
  (congrArg card (Extra.recover J)).symm.trans (Extra.count _ _)

theorem real_prefix (m n : ℕ) (b : Mem Bool) :
    front m n (chosen (m+n) b) = chosen m b := by
  ext i
  rw [front_iff,chosen_iff,chosen_iff]
  rfl

theorem head_axis (s : Names a d) (z : k ∈ front m n J) :
    a.leg (k,false) ∈ chosenAxes (atoms m n (route m n d u)) J := by
  refine ⟨k.castAdd n,(front_iff J k).mp z,?_⟩
  rw [place_real s]
  exact in_legs.mpr ⟨_,rfl⟩

theorem tail_axis (s : ∀ i : Fin n, u i.val = (root i).val) (z : x ∈ back m n J) :
    x ∈ chosenAxes (atoms m n (route m n d u)) J := by
  refine ⟨Virtual.tag m x,(back_iff J x).mp z,?_⟩
  rw [place_virtual s]
  exact Set.mem_insert _ _

/-! Bound the combined tag count even in the absence of any observation or distance estimates. -/
theorem labels_le (s : Names a d) (h : ∀ i : Fin n, u i.val = (root i).val)
    (q : ∀ i ∈ chosenAxes (atoms m n (route m n d u)) J, i ∈ Z) :
    J.card ≤ 2*Z.length := by
  have r : (front m n J).card ≤ Z.toFinset.card := by
    apply card_le_card_of_injOn (fun k => a.leg (k,false))
    · exact fun k e => List.mem_toFinset.mpr (q _ (head_axis s e))
    · exact fun _ _ _ _ e => congrArg Prod.fst (a.pair e)
  have l : back m n J ⊆ Z.toFinset :=
    fun _ e => List.mem_toFinset.mpr (q _ (tail_axis h e))
  rw [parts J,two_mul]
  exact add_le_add (r.trans (List.toFinset_card_le Z))
    ((card_le_card l).trans (List.toFinset_card_le Z))

end NR53.Branched.Rescan.Period.Mark
