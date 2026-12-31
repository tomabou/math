import Rank2.Online.Address
import Rank2.Front.Paid

/-! The owner array stores zero for a free site and j+1 for a site
held by j. Insertions and erasures iterate over individual sites. -/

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
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

namespace Round
open Code Internal
variable {z : Fin d → K} {D₂ : Forest.EntryTable m 2 K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y : Lens.Banks m K}
  {E E' : Finset (Line m)} {f f' : Jobs m}

variable {a₀ : Gear d m k} {ρ : Rates} {C₀ : Cover m} 

variable {t t' : Trail m} {G G' : Area m}

variable {u₁ u₂ : Roster m}

variable [DecidableEq K] {owner : Fin m → ℕ} {W : Wire} {x₀ : W K}


abbrev Owners (m : ℕ) := Table (Fin m) Index

structure Exact (u : Roster m) (v : Fin m → ℕ) : Prop where
  at_site : ∀ j ∈ u.held, ∀ i ∈ u.area j, v i = j.val+1
  some : ∀ i, 1 ≤ v i → ∃ j ∈ u.held, i ∈ u.area j

theorem Exact.hit (he : Exact u₁ owner) (hi : owner i = j.val+1) :
    j ∈ u₁.held ∧ i ∈ u₁.area j := by
  obtain ⟨r,hr,hh⟩ := he.some i (by omega)
  have : r = j := Fin.ext (Nat.succ.inj ((he.at_site _ hr _ hh).symm.trans hi))
  subst r;exact ⟨hr,hh⟩

theorem exact_empty (m : ℕ) : Exact (Roster.empty m) (fun _ => 0) :=
  ⟨fun _ h => (notMem_empty _ h).elim,fun _ h => by omega⟩

def set (S : Area m) (x : ℕ) (v : Fin m → ℕ) (i : Fin m) := if i ∈ S then x else v i

def paintList (x : ℕ) : List (Fin m) → Code (Owners m) (Owners m)
  | [] => .arg
  | i::l => .seq (paintList x l) (.write .arg (.addr i) (.number x))

def paint (S : Area m) (x : ℕ) : Code (Owners m) (Owners m) := paintList x (Online.ordered S)

theorem paintList_ok (g : Gauge K) (v : Fin m → ℕ) (x : ℕ) (L : List (Fin m)) :
    Meets ((paintList x L).run (height g) v) (set L.toFinset x v) (3*L.length) 0 := by
  induction L with
  | nil =>
    have he : set (∅ : Area m) x v = v := by ext;simp [set]
    rw [paintList,List.toFinset_nil,he];exact ⟨rfl,le_rfl,le_rfl⟩
  | cons i L ih =>
    have hu : set (i::L).toFinset x v = Function.update (set L.toFinset x v) i x := by
      ext j
      by_cases he : j = i
      · subst j; simp [set]
      simp [set,he]
    have hw : Meets ((.write .arg (.addr i) (.number x) : Code (Owners m) (Owners m)).run
        (height g) (set L.toFinset x v)) (Function.update (set L.toFinset x v) i x) 3 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    rw [paintList,hu,List.length_cons]
    exact (seq_meets ih hw).weaken (by omega) le_rfl

theorem paint_ok (g : Gauge K) (v : Fin m → ℕ) (S : Area m) (x : ℕ) :
    Meets ((paint S x).run (height g) v) (set S x v) (3*S.card) 0 := by
  simpa only [paint,Online.ordered_toFinset,Online.length_ordered] using paintList_ok g v x (Online.ordered S)

end Round
end Rank2.Local
