import Rank2.Dead.Enabled
import Rank2.Dead.Read
/-! Change precisely the affected leaves. The symbols and the auxiliary
address table are shared by all the calls. -/


set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}
open Finset
open scoped Classical
variable {s : Shelf m k} {f f' : Jobs m}

namespace Lens
variable {E E' : Finset (Line m)} {z : Fin d → K} {V V' : Line m → Line m → K}
  {a₀ b₀ y₀ : Index m K} {R : Fin (2*m) → Fin (2*m) → Fin (2*m)}
  {P₀ : ℕ[X]} {label : Fast.Labels d (2*m)}
open Internal Code
variable [DecidableEq K] {b : ℕ}

abbrev Editor (d m : ℕ) := Keys.Tree.Edit d (2*m) (Source m) (tree m)
def fixW (m w : ℕ) := Keys.Tree.tar (tree m) (2*m) w (colW m)

def repair (a : Fast.Labels d (2*m)) (p : Fill m) (E : Finset T) :
    Code (Editor d m) (Index m) :=
  .seq (Keys.Tree.edits a (tree m) p E.toList) .snd

theorem repair_ok {fill : Fill m} (ha : Fast.LabelsOK label w P₀) (hz : Stage.Alphabet g h z)
    (hi : Indexed g h B V a₀) (he : ∀ e ∉ E, V' e = V e)
    (hp : ∀ e, Cost g (fill e) (B,u) ((outgoingTable B V').col e) (colW m) h)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    ∃ y, Meets ((repair label fill E).run (height g) (((z,R),B,u),a₀)) y
      (E.card*fixW m w) (Keys.bump P₀ (2*m) h) ∧ Indexed g h B V' y := by
  have hh : ∀ e ∉ E.toList, ∀ i, outgoingTable B V' i e = outgoingTable B V i e := by
    intro e hn i; simp only [outgoingTable,of_apply,he e (by simpa using hn)]
  obtain ⟨y,hy,hs⟩ := Keys.Tree.edits_ok (p:=fill) (v₀:=(B,u)) ha hz
    (OnlineLocal.built m).1 hi hh (fun e _ => hp e) R
  rw [length_toList] at hy
  have hr : Meets ((.snd : Code (Editor d m) (Index m)).run (height g)
      (((z,R),B,u),y)) y 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨y,(seq_meets hy hr).weaken le_rfl (by omega),hs⟩

def retire (a : Fast.Labels d (2*m)) (C C' : Route m) : Code (Editor d m) (Index m) :=
  repair a (off C') (sites (C'.dead \ C.dead))

theorem retire_ok {C' : Route m} (ha : Fast.LabelsOK label w P₀) (hz : Stage.Alphabet g h z)
    (hb : Small g b B) (ht : colH b ≤ h)
    (hi : Indexed g h B (dormant C K) a₀) (he : C.dead ⊆ C'.dead)
    (u : T → K) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    ∃ y, Meets ((retire label C C').run (height g) (((z,R),B,u),a₀)) y
      (2*(C'.dead \ C.dead).card*fixW m w) (Keys.bump P₀ (2*m) h) ∧
        Indexed g h B (dormant C' K) y := by
  rw [←sites_count]
  exact repair_ok ha hz hi (fun _ hn => dormant_eq he hn) (fun e => off_ok hb ht _ e u) R

def updateCols (a : Fast.Labels d (2*m)) (u : Cover m) (E E' : Finset T) :
    Code (Editor d m) (Index m) :=
  repair a (onCols u E') (diff E E')

theorem update_ok (ha : Fast.LabelsOK label w P₀) (hz : Stage.Alphabet g h z)
    (hb : Small g b B) (hu : ∀ i, height g (l'.raw i) ≤ b) (ht : colH b ≤ h)
    (hi : Indexed g h B (enabled l E) a₀) (hd : Dropped l l') (he : E ⊆ l.page.active)
    (E' : Finset T) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    ∃ y, Meets ((updateCols label l'.page E E').run (height g) (((z,R),B,l'.raw),a₀)) y
      ((diff E E').card*fixW m w) (Keys.bump P₀ (2*m) h) ∧ Indexed g h B (enabled l' E') y :=
  repair_ok ha hz hi (fun _ hn => kept hd he (diff_out hn)) (on_ok hb hu ht E') R

end Lens
end Rank2.Local
