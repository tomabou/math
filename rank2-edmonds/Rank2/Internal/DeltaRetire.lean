import Rank2.Internal.DeltaCollect
import Rank2.Internal.DeltaFix

/-! Retired variables contribute columns of the original matrix.
A skip event deletes one specified column directly. -/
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


theorem discard_ok (ha : Fast.LabelsOK label w P) (hz : Stage.Alphabet g h z)
    (hb : Small g b B) (hu : ∀ i, height g (l.raw i) ≤ b) (ht : colH b ≤ h)
    (hi : Indexed g h B (enabled l (l.page.active \ E)) a) (e : Line m)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    ∃ y, Meets ((discard label l.page e).run (height g) (((z,R),B,l.raw),a)) y
      (fixW m w) (Keys.bump P (2*m) h) ∧
      Indexed g h B (enabled l (l.page.active \ insert e E)) y := by
  have he : ∀ i ∉ [e], enabled l (l.page.active \ insert e E) i =
      enabled l (l.page.active \ E) i := by
    intro i hn
    have hh : i ≠ e := by simpa using hn
    simp [enabled,hh]
  obtain ⟨y,hy,hi'⟩ := script_ok (p:=onCols l.page ∅) ha hz hi he
    (fun i hi => blank_ok hb hu ht (by simp [List.mem_singleton.mp hi])) R
  exact ⟨y,(Code.seq_meets hy (finish_ok ..)).weaken (by simp) (by omega),hi'⟩

def identityColumn (m : ℕ) : Fill m :=
  fun e => .tab fun i => .get .fst ((Square.equiv m).symm i) e

theorem identityColumn_ok (hb : Small g b B) (ht : colH b ≤ h)
    (he : e.1 ∈ C.dead) (t : Line m → K) :
    Cost g (identityColumn m e) (B,t)
      ((outgoingTable B (dormant C K)).col e) (colW m) h := by
  have eq : identityColumn m e = off C e := by simp [identityColumn,Lens.off,he]
  rw [eq]
  exact off_ok hb ht C e t

def recover (label : Fast.Labels d (2*m)) (C C' : Route m) :
    Code (Editor d m) (Lens.Index m) :=
  (retiring C C').route fun r => .seq (script label (identityColumn m) r) .snd

theorem recover_ok (ha : Fast.LabelsOK label w P) (hz : Stage.Alphabet g h z)
    (hb : Small g b B) (ht : colH b ≤ h)
    (hi : Indexed g h B (dormant C K) a) (he : C.dead ⊆ C'.dead)
    (t : Line m → K) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    ∃ y, Meets ((recover label C C').run (height g) (((z,R),B,t),a)) y
      (58*m+2*(C'.dead \ C.dead).card*fixW m w) (Keys.bump P (2*m) h) ∧
        Indexed g h B (dormant C' K) y := by
  have hh : ∀ i ∉ picked (sites (C'.dead \ C.dead)), dormant C' K i = dormant C K i := by
    intro i hn
    exact dormant_eq he fun hk => hn (picked_mem.mpr hk)
  obtain ⟨y,hy,hi'⟩ := script_ok (p:=identityColumn m) ha hz hi hh
    (fun i hi => identityColumn_ok hb ht
      (Finset.mem_sdiff.mp (sites_mem.mp (picked_mem.mp hi))).1 t) R
  have hp := retiring_ok g (W:=Editor d m) (((z,R),B,t),a) C C'
  exact ⟨y,(hp.route (Code.seq_meets hy (finish_ok ..))).weaken (by simp) (by omega),hi'⟩

end Rank2.Local.Delta
