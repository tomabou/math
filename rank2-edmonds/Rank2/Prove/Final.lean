import Rank2.Prove.Extract
/-! The possible exits from repeated passes and how the final answer
is obtained in either case. -/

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

namespace Verify
variable [DecidableEq K] {L₁ L₂ L₃ : ℕ[X]} {G t : ℕ} {a₁ c₁ : ℝ}
  {α₀ : Square.Routine d q 1} {β₀ : Reach.Tools d q}

variable {A₀ : Matrix (Fin n) (Line m) K} {D₀ : Matrix (Line m) (Fin p) K}


abbrev Exit (n m : ℕ) := Option (Fin n × Area m)

def HasExit (k : ℕ) (A : Matrix (Fin n) T K) (B : Mid m K) (D : Matrix T (Fin p) K) :
    Exit n m → Prop
  | none => Large.response A B D univ * k^2 ≤ 32*m
  | some (i,S) => S.card ≤ slots k ∧ ¬ Clip B D S (A.row i)

def Answer (k : ℕ) (z : Fin d → K) (A : Matrix (Fin n) T K) (B : Mid m K)
    (D : Matrix T (Fin p) K) (y : Out m K) :=
  SmallSupport (slots k) z y.2 ∧
  (y.1 = true → regular B (scales y.2) ∧ A*res B (scales y.2)*D ≠ 0) ∧
  (y.1 = false → Large.response A B D univ*k^2 ≤ 100*m)

def noMove (d n p m : ℕ) : Improve.Step d n p m :=
  .pair (.flag false) (.tab fun _ => .lit false)

theorem noMove_ok (g : Gauge K) (x : Improve.Data d n p m K) :
    Meets ((noMove d n p m).run (height g) x) (false,0) (1+3*m) 2 := by
  have h₁ : Meets ((.flag false : Code (Improve.Data d n p m) _).run (height g) x)
      false 1 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : ∀ _ : Fin m, Meets ((.lit false : Code (Improve.Data d n p m) _).run
      (height g) x) 0 1 2 := fun _ => (Cost.lit g x false).run
  exact (pair_meets h₁ (Code.tab_meets (p:=fun _ : Fin m => .lit false)
    (v:=fun _ : Fin m => 0) h₂)).weaken (by simp [mul_comm]) le_rfl

def selectRow (d p : ℕ) (i : Fin n) (m : ℕ) :
    Code (Improve.Data d n p m) (Data d m (Fin p)) :=
  .pair (.pair .fst (.pair (.seq .snd (.seq .snd .fst)) (.atIdx (.seq .snd .fst) i)))
    (.seq .snd (.seq .snd .snd))

theorem selectRow_ok (i : Fin n) (g : Gauge K) (z : Fin d → K) (A : Matrix (Fin n) T K)
    (B : Mid m K) (D : Matrix T (Fin p) K) :
    Meets ((selectRow d p i m).run (height g) (z,A,B,D)) ((z,B,A.row i),D) 2 0 :=
  ⟨rfl,le_rfl,le_rfl⟩

def conclude (f : Square.Routine d q 1) (kit : Reach.Tools d q) (p : ℕ) :
    Exit n m → Finish (Improve.Data d n p m) m
  | none => Flow.fixed (noMove d n p m)
  | some (i,S) => Flow.after (selectRow d p i m) (extract f kit S (Fin p))

def concludeW (m p q : ℕ) (D : ℝ) (w : ℕ) :=
  max ((1+3*m:ℕ):ℝ) (2+extractW m p q D w)

def concludeH (P Q : ℕ[X]) (d q G h t : ℕ) := max 2 (extractH P Q d q G h t)

theorem raised (i : Fin n) (j : Fin p)
    (he : replicateRow Unit (A₀.row i) * res B (scales x) * replicateCol Unit (D₀.col j) ≠ 0) :
    A₀ * res B (scales x) * D₀ ≠ 0 := by
  intro hz
  apply he
  ext _ _
  exact congrFun (congrFun hz i) j

end Verify
end Rank2.Local

