import Rank2.Internal.DeltaList

/-! Repair the tree by reading an explicit list, with a single column
generator shared by all entries. We need correctness only at addresses
actually present in the list. -/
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

def script (label : Fast.Labels d (2*m)) (p : Fill m) (l : List (Line m)) :
    Code (Editor d m) (Editor d m) :=
  Keys.Tree.edits label (tree m) p l

theorem script_ok {p : Fill m} {r : List (Line m)}
    (ha : Fast.LabelsOK label w P) (hz : Stage.Alphabet g h z)
    (hi : Indexed g h B V a) (he : ∀ e ∉ r, V' e = V e)
    (hp : ∀ e ∈ r, Cost g (p e) (B,t) ((outgoingTable B V').col e) (colW m) h)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    ∃ y, Meets ((script label p r).run (height g) (((z,R),B,t),a)) (((z,R),B,t),y)
      (r.length*fixW m w) (Keys.bump P (2*m) h) ∧ Indexed g h B V' y := by
  have hh : ∀ e ∉ r, ∀ i, outgoingTable B V' i e = outgoingTable B V i e := by
    intro e hn i
    simp only [outgoingTable,of_apply,he e hn]
  exact Keys.Tree.edits_ok (p:=p) (v₀:=(B,t)) ha hz
    (OnlineLocal.built m).1 hi hh hp R

theorem finish_ok (a : Lens.Index m K) (z : Fin d → K) (B : Mid m K)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) (t : Line m → K) (g : Gauge K) :
    Meets ((.snd : Code (Editor d m) (Lens.Index m)).run (height g) (((z,R),B,t),a)) a 0 0 :=
  ⟨rfl,le_rfl,le_rfl⟩

def discard (label : Fast.Labels d (2*m)) (u : Cover m) (e : Line m) :
    Code (Editor d m) (Lens.Index m) :=
  .seq (script label (onCols u ∅) [e]) .snd

theorem blank_ok (hb : Small g b B) (hu : ∀ i, height g (l.raw i) ≤ b) (ht : colH b ≤ h)
    (he : e ∉ E) :
    Cost g (onCols l.page ∅ e) (B,l.raw)
      ((outgoingTable B (enabled l E)).col e) (colW m) h := by
  have eq : (outgoingTable B (enabled l E)).col e =
      (outgoingTable B (enabled l ∅)).col e := by
    funext j
    simp [outgoingTable,enabled,he]
  rw [eq]
  exact on_ok hb hu ht ∅ e

end Rank2.Local.Delta
