import Rank2.Device.Indices.Lanes
import Rank2.Device.Indices.Codes
import Rank2.OnlineFrame.Packed
import Rank2.OnlineFrame.Labels

/-!
Both directions of the physical rank table for frames. Unoccupied
cells in the reverse lookup vector are also included in the bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Rank2.Device.Indices
open Online Online.Address OnlineFrame

variable {I : Type} [Address I] {m n p : ℕ}

theorem recording (d : ℕ) (l : List I) (o : ℕ) (a : Vector ℕ (span I))
    (h : o+l.length ≤ d) (ha : ∀ i, a.get i ≤ d) :
    ∀ i, (record a o l).val.get i ≤ d := by
  induction l generalizing a o with
  | nil => exact ha
  | cons j l ih =>
    rw [record]
    have ht : o+1+l.length ≤ d := by rw [List.length_cons] at h;omega
    apply ih _ _ ht
    intro i
    by_cases he : idx j = i
    · subst i
      have h₀ : (a.set (idx j) o).get (idx j) = o := Vector.getElem_set_self (idx j).isLt
      exact h₀.le.trans (by omega)
    exact (Vector.getElem_set_ne _ _ (mt Fin.ext he)).le.trans (ha i)

theorem recorded [Fintype I] (l : List I) (hs : Sorted l) (hf : ∀ i, i ∈ l) :
    let x := (OnlineFrame.pack l hs hf).val
    x.n.size ≤ (span I).size ∧ (∀ i, (x.addr.get i).size ≤ (span I).size) ∧
    (@Labels I x.number (span I).size) ∧
    ∀ j, (key (x.data.get j)).size ≤ (span I).size := by
  intro x
  have h : x.n ≤ span I :=
    (@Numbered.size_card _ x.number _).le.trans (card_span I)
  refine ⟨Nat.size_le_size h,fun i => Nat.size_le_size ?_,
    @labels_ambient I x.number _ _,fun _ => key_size _⟩
  apply recording _ l 0 _ (by rw [zero_add];exact h)
  intro i
  simp [Vector.get]

theorem table [Fintype I] (u : Packed I) {J : Type} [Address J] :
    ∀ v : @NamesTable I J u.number, ∀ i,
      (u.number.code i).val.size ≤ (span I).size ∧
      (key (@readNames I J u.number v i)).size ≤ max (span I).size (span J).size+1 := by
  intro v i
  let _ := u.number
  exact ⟨(@labels_ambient I u.number _ _).positions _, (key_size _).trans
    ((sum_size J I).trans (by rw [max_comm]))⟩

open Forest Epoch UniformForest.Interior
variable {Y : Memory m p} {W : Wire} {s : Lane m p}

/-- The panel incidence matrix uses a product of a row and a tagged
row-or-line coordinate. A sparse row keeps its original key. -/
theorem frame {e : I → Line m} {B : Support m} (h : (span I).size ≤ m.size+6)
    (l : Space.Stand W B e) :
    (span (Frame.RealSlot l.labels)).size ≤ m.size+6 ∧
    (span (Frame.Program.Cells (Space.Slots B e) (Line m))).size ≤ 2*m.size+13 := by
  have h₁ : (span (Line m)).size ≤ m.size+2 := product_size (Fin m) (Fin 2)
  have h₂ : (span (Space.Slots B e)).size ≤ m.size+6 := h
  exact ⟨h, (product_size _ _).trans ((Nat.add_le_add h₂ (sum_size _ _)).trans
    (by omega))⟩

theorem new_frame (v : Resident s) {l : Thin.Choice (Line m)}
    (hi : Function.Injective (Swing.pivot s l)) {B : Support m}
    (z : Space.Stand W B (Swing.pivot s l)) :
    (span (Frame.RealSlot z.labels)).size ≤ m.size+6 ∧
    (span (Frame.Program.Cells (Space.Slots B (Swing.pivot s l)) (Line m))).size ≤
      2*m.size+13 :=
  frame (stretched v hi).1 z

omit [Address I] in
theorem canvas [Fintype I] {e : I → Line m} (l : Space.Stands W Y e) :
    (span (Subtype (Canvas.Hit l))).size ≤ 2*m.size+4 := by
  have h : (span (Line m)).size ≤ m.size+2 := product_size (Fin m) (Fin 2)
  exact (product_size (Line m) (Line m)).trans (by omega)

end Rank2.Device.Indices
