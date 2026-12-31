import Rank2.Cycle.Plan
/-! The two views of the very same execution state. Both conversions
are just projections and pairs of array handles. -/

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

open Code Forest Internal
variable {z : Fin d → K} {D₂ : EntryTable m 2 K} {f : Jobs m} {r₀ : ℝ}
  {s s' : Shelf m k} {w₁ : Wish m}

namespace Cycle
variable {A₀ : Matrix (Fin n) (Line m) K} {D₀ : Matrix (Line m) (Fin p) K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y Y' : Lens.Banks m K}
  {V V' : Shelf.Cache k (7*m) K} {j₁ j₂ : ℕ} {w₀ w₁ w₂ : ℝ}

variable {a₀ : Gear d m k} {ρ : Rates}

variable [DecidableEq K]


abbrev Extra (m k n : ℕ) := Both (Mat (Fin n) (Line m)) (Shelf.Cache k (7*m))
abbrev Aux (m n : ℕ) := Both (Mat (Fin n) (Line m)) (Both (Keys.Dict (2*m)) (Lens.Banks m))
abbrev Board (d m k n : ℕ) := Both (Round.State d m) (Extra m k n)
abbrev Tabletop (d m k n : ℕ) := Both (History.Source d m k (7*m)) (Aux m n)

def board (z : Fin d → K) (A : Matrix (Fin n) T K) (B : Mid m K) (D : EntryTable m 2 K)
    (l : Log m K) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) (Y : Lens.Banks m K)
    (v : Shelf.Cache k (7*m) K) : Board d m k n K := (Round.state z B D l R Y,A,v)

def table (z : Fin d → K) (A : Matrix (Fin n) T K) (B : Mid m K) (D : EntryTable m 2 K)
    (l : Log m K) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) (Y : Lens.Banks m K)
    (v : Shelf.Cache k (7*m) K) : Tabletop d m k n K := (load z B D v l,A,R,Y)

def beginBatch (d m k n : ℕ) : Code (Board d m k n) (Tabletop d m k n) :=
  .pair (.pair (.pair (.seq .fst (.seq .fst .fst)) (.seq .snd .snd))
                 (.seq .fst (.seq .fst (.seq .snd .fst))))
    (.pair (.seq .snd .fst) (.pair (.seq .fst (Round.dict d m)) (.seq .fst .snd)))

def endBatch (d m k n : ℕ) : Code (Tabletop d m k n) (Board d m k n) :=
  .pair (.pair (.pair (.seq .fst (.seq .fst .fst))
                  (.pair (.seq .fst .snd) (.seq .snd (.seq .snd .fst))))
             (.seq .snd (.seq .snd .snd)))
    (.pair (.seq .snd .fst) (.seq .fst (.seq .fst .snd)))

theorem beginBatch_ok :
    Meets ((beginBatch d m k n).run (height g) (board z A₀ B D₂ l R Y V))
      (table z A₀ B D₂ l R Y V) 0 0 := ⟨rfl,le_rfl,le_rfl⟩

theorem endBatch_ok :
    Meets ((endBatch d m k n).run (height g) (table z A₀ B D₂ l R Y V))
      (board z A₀ B D₂ l R Y V) 0 0 := ⟨rfl,le_rfl,le_rfl⟩

def screen (d m k n : ℕ) : Code (Board d m k n) (Verify.Left m (Fin n)) :=
  .pair (.seq .snd .fst) (.seq .fst (Round.raw d m))

theorem screen_ok :
    Meets ((screen d m k n).run (height g) (board z A₀ B D₂ l R Y V))
      (A₀,l.raw) 0 0 := ⟨rfl,le_rfl,le_rfl⟩

end Cycle
end Rank2.Local

