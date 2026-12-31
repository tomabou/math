import Rank2.Begin.Plan
/-! Form the two-column problem on a snapshot of the original terminal
matrix, charging the reads, comparisons and output allocation. -/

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

namespace Improve
variable {A₀ : Matrix (Fin n) (Line m) K} {D₀ : Matrix (Line m) (Fin p) K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y Y' : Lens.Banks m K}
  {V V' : Shelf.Cache k (7*m) K} {j₁ j₂ : ℕ} {w₀ w₁ w₂ : ℝ}

variable {a₀ : Gear d m k} {ρ : Rates}

variable [DecidableEq K]


def rightSide (a : Gear d m k) (n p : ℕ) : Code (Data d n p m) (Mat T (Fin 2)) :=
  .seq (.pair .fst (.seq .snd (.seq .snd .snd)))
    (Keys.compress a.alphabet a.cycle.pass.label (Fin p))

def immutable (a : Gear d m k) (n p : ℕ) : Code (Data d n p m) (Round.Fixed d m) :=
  .pair (.pair .fst (.pair (.seq .snd (.seq .snd .fst)) (rightSide a n p)))
    (.pair (writeFile _ m) (Keys.blank (2*m)))

def fixedW (m p w : ℕ) := Keys.pay (2*m) p w + 12*m + (2*m)*(2*m*3+2)

theorem rightSide_ok (hc : Licensed a₀ h ρ) (hz : Stage.Alphabet g h z)
    (ha : Small g h D₀) (A : Matrix (Fin n) T K) (B : Mid m K) :
    ∃ D₂ : EntryTable m 2 K,
      Meets ((rightSide a₀ n p).run (height g) (z,A,B,D₀)) D₂
        (Keys.pay (2*m) p ρ.cycle.pass.sort) ρ.cycle.input ∧
      Small g ρ.cycle.input D₂ ∧ Share D₂ D₀ := by
  obtain ⟨P,hp,ht⟩ := hc.right
  obtain ⟨E,he,hh⟩ := Keys.replace_ok (D:=D₀)
    (OnlineLocal.number m) a₀.alphabet hp hz ha hc.two
  rw [Fintype.card_fin p] at he
  have he' : Meets ((.pair .fst (.seq .snd (.seq .snd .snd)) :
      Code (Data d n p m) (Both (Point d) (Mat T (Fin p)))).run (height g)
        (z,A,B,D₀)) (z,D₀) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨E,(seq_meets he' he.run).weaken (by omega) (by omega),he.low.mono ht,hh.symm⟩

theorem immutable_ok (hc : Licensed a₀ h ρ) (hz : Stage.Alphabet g h z)
    (ha : Small g h D₀) (A : Matrix (Fin n) T K) (B : Mid m K) :
    ∃ D₂ : EntryTable m 2 K,
      Meets ((immutable a₀ n p).run (height g) (z,A,B,D₀))
        (Round.fixed z B D₂ (Cycle.empty m K) (fun i _ => i))
        (fixedW m p ρ.cycle.pass.sort) ρ.cycle.input ∧
      Small g ρ.cycle.input D₂ ∧ Share D₂ D₀ := by
  obtain ⟨E,he,hh,hr⟩ := rightSide_ok hc hz ha A B
  let x : Data d n p m K := (z,A,B,D₀)
  have hz' : Meets ((.fst : Code (Data d n p m) _).run (height g) x) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hb : Meets ((.seq .snd (.seq .snd .fst) : Code (Data d n p m) _).run (height g) x) B 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hw := pair_meets (writeFile_ok (W:=Data d n p m) g x m)
    (Keys.blank_ok (A:=Data d n p m) g x (2*m)).run
  refine ⟨E,(pair_meets (pair_meets hz' (pair_meets hb he)) hw).weaken ?_ ?_,hh,hr⟩
  · unfold fixedW;omega
  have := hc.cycle.two
  omega

end Improve
end Rank2.Local
