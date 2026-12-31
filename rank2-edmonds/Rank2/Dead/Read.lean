import Rank2.Dead.Target
/-! Materialize exactly one column from B or one of its two-term
linear combinations. All matrix entries are read separately. -/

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


abbrev Source (m : ℕ) := Both (Mat (Line m) (Line m)) (Flat.Weights m)
abbrev Fill (m : ℕ) := Line m → Code (Source m) (Point (2*m))

def off (C : Route m) : Fill m :=
  fun e => .tab fun i =>
    if e.1 ∈ C.dead then .get .fst ((Square.equiv m).symm i) e else .lit false

def atRec (u : Cover m) (E : Finset T) (e : T) (i : Fin (2*m)) : Code (Source m) Scalar :=
  if e ∈ E then
    match u.recs e with
    | none => .lit false
    | some o => .sub (.get .fst ((Square.equiv m).symm i) o.ends.l)
      (.mul (.atIdx .snd e) (.get .fst ((Square.equiv m).symm i) o.ends.r))
  else .lit false

def onCols (u : Cover m) (E : Finset T) : Fill m := fun e => .tab (atRec u E e)

def colW (m : ℕ) := 2*m*14
def colH (b : ℕ) := b+(b+b+3)+3

theorem off_ok (hb : Small g b B) (ht : colH b ≤ h) (C : Route m) (e : T) (u : T → K) :
    Cost g (off C e) (B,u) ((outgoingTable B (dormant C K)).col e) (colW m) h := by
  rw [show colW m = Fintype.card (Fin (2*m))*(12+2) by simp [colW]]
  apply Cost.table (w:=12)
  intro i
  change Cost g _ _ (outgoingTable _ _ _ _) _ _
  rw [off_entry]
  unfold colH at ht
  split
  · exact ((Cost.fst (B:=Mat T T) (D:=Flat.Weights m) (y:=B) (g:=g) (h:=b) hb u).cell
      _ _).weaken (by decide) (by omega)
  exact (Cost.lit _ _ false).weaken (by decide) (by omega)

theorem rec_ok (hb : Small g b B) (hu : ∀ i, height g (l.raw i) ≤ b) (ht : colH b ≤ h)
    (E : Finset T) (e : T) (i : Fin (2*m)) :
    Cost g (atRec l.page E e i) (B,l.raw) (outgoingTable B (enabled l E) i e) 12 h := by
  have hl : Cost g (.lit false : Code (Source m) Scalar) (B,l.raw) 0 12 h :=
    (Cost.lit _ _ false).weaken (by decide) (by unfold colH at ht;omega)
  by_cases he : e ∈ E
  · cases hr : l.recs e with
    | none =>
      simpa [atRec,Book.page,outgoingTable,enabled,he,hr,normals,Matrix.mulVec,dotProduct]
        using hl
    | some o =>
      have h₁ := Cost.fst (B:=Mat T T) (D:=Flat.Weights m) (y:=B) (g:=g) (h:=b) hb l.raw
      have h₂ := Cost.snd (A:=Mat T T) (B:=Flat.Weights m) (y:=l.raw) (g:=g) (h:=b) B hu
      rw [on_entry _ hr he]
      simp only [atRec,Book.page,he,ite_true,hr]
      exact ((h₁.cell _ _).sub ((h₂.get e).mul (h₁.cell _ _))).weaken le_rfl ht
  simpa [atRec,outgoingTable,enabled,he] using hl

theorem on_ok (hb : Small g b B) (hu : ∀ i, height g (l.raw i) ≤ b) (ht : colH b ≤ h)
    (E : Finset T) (e : T) :
    Cost g (onCols l.page E e) (B,l.raw) ((outgoingTable B (enabled l E)).col e) (colW m) h := by
  rw [show colW m = Fintype.card (Fin (2*m))*(12+2) by simp [colW]]
  exact Cost.table (rec_ok hb hu ht E e)

end Lens
end Rank2.Local

