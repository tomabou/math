import Rank2.Internal.DeltaCollect
import Rank2.Internal.DeltaFix

/-! Use two lists to repair all changed equation columns. First activate
the new ones, then zero those no longer active. The first pass leaves
the union as its intermediate range of enabled equations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Delta
open History Large Large.Flow Internal
variable {m k d h b w : ℕ} {W : Wire} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {x : W K} {e : Line m} {E E' : Finset (Line m)}
  {C C' : Route m} {u u' : Cover m} {l l' : Log m K}

open Matrix Run Lens
variable {P : Polynomial ℕ} {label : Fast.Labels d (2*m)}
  {z : Fin d → K} {B : Mid m K} {R : Fin (2*m) → Fin (2*m) → Fin (2*m)}
  {V V' : Line m → Line m → K} {a : Lens.Index m K} {t : Line m → K}


theorem on_ok (hb : Small g b B) (hu : ∀ i, height g (l.raw i) ≤ b) (ht : colH b ≤ h)
    (he : e ∈ E) :
    Cost g (onCols l.page Finset.univ e) (B,l.raw)
      ((outgoingTable B (enabled l E)).col e) (colW m) h := by
  have eq : (outgoingTable B (enabled l E)).col e =
      (outgoingTable B (enabled l Finset.univ)).col e := by
    funext i
    simp [outgoingTable,enabled,he]
  rw [eq]
  exact Lens.on_ok hb hu ht _ e

def replay (label : Fast.Labels d (2*m)) (u : Cover m) (r : List (Line m) × List (Line m)) :
    Code (Editor d m) (Lens.Index m) :=
  .seq (script label (onCols u Finset.univ) r.1)
    (.seq (script label (onCols u ∅) r.2) .snd)

theorem replay_ok (ha : Fast.LabelsOK label w P) (hz : Stage.Alphabet g h z)
    (hb : Small g b B) (hu : ∀ i, height g (l'.raw i) ≤ b) (ht : colH b ≤ h)
    (hi : Indexed g h B (enabled l E) a) (hd : Dropped l l') (he : E ⊆ l.page.active)
    (E' : Finset (Line m)) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    ∃ y, Meets ((replay label l'.page (picked (E' \ E),picked (E \ E'))).run (height g)
      (((z,R),B,l'.raw),a)) y ((Lens.diff E E').card*fixW m w) (Keys.bump P (2*m) h) ∧
        Indexed g h B (enabled l' E') y := by
  have h₁ : ∀ e ∉ picked (E' \ E), enabled l' (E ∪ E') e = enabled l E e := by
    intro e hn
    apply kept hd he
    simp only [picked_mem,Finset.mem_sdiff,Finset.mem_union] at *
    tauto
  obtain ⟨y,hy,hi'⟩ := script_ok (p:=onCols l'.page Finset.univ) ha hz hi h₁
    (fun e hh => on_ok hb hu ht
      (Finset.mem_union_right _ (Finset.mem_sdiff.mp (picked_mem.mp hh)).1)) R
  have h₂ : ∀ e ∉ picked (E \ E'), enabled l' E' e = enabled l' (E ∪ E') e := by
    intro e hn
    have hs : e ∈ E ∪ E' ↔ e ∈ E' := by
      simp only [picked_mem,Finset.mem_sdiff,Finset.mem_union] at *
      tauto
    simp [enabled,hs]
  obtain ⟨y',hy',hy''⟩ := script_ok (p:=onCols l'.page ∅) ha hz hi' h₂
    (fun e hh => blank_ok hb hu ht (Finset.mem_sdiff.mp (picked_mem.mp hh)).2) R
  have he' : Disjoint (E' \ E) (E \ E') := by
    exact Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1
  refine ⟨y',(Code.seq_meets hy (Code.seq_meets hy' (finish_ok ..))).weaken ?_ (by omega),hy''⟩
  simp [Lens.diff,Finset.card_union_of_disjoint he',Nat.add_mul]

def applyAll (label : Fast.Labels d (2*m)) (u u' : Cover m) (E : Finset (Line m)) :
    Code (Editor d m) (Lens.Index m) :=
  (toggles u u' E).route (replay label u')

theorem applyAll_ok (ha : Fast.LabelsOK label w P) (hz : Stage.Alphabet g h z)
    (hb : Small g b B) (hu : ∀ i, height g (l'.raw i) ≤ b) (ht : colH b ≤ h)
    (hi : Indexed g h B (enabled l (l.page.active \ E)) a) (hd : Dropped l l')
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    ∃ y, Meets ((applyAll label l.page l'.page E).run (height g) (((z,R),B,l'.raw),a)) y
      (128*m+(Lens.diff (l.page.active \ E) l'.page.active).card*fixW m w)
      (Keys.bump P (2*m) h) ∧ Indexed g h B (enabled l' l'.page.active) y := by
  obtain ⟨y,hy,hi'⟩ := replay_ok ha hz hb hu ht hi hd Finset.sdiff_subset l'.page.active R
  have hp := toggles_ok g (W:=Editor d m) (((z,R),B,l'.raw),a) l.page l'.page E
  exact ⟨y,(hp.route hy).weaken le_rfl (by omega),hi'⟩

end Rank2.Local.Delta
