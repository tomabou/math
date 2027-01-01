import FastLDMI.Arms.DNS.Produce
import FastLDMI.Arms.TF.Unique
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Deterministic near-quadratic splitting

The input sparse lists use the fixed axis order `d`. The integer `k` is
a supplied height bound, valid whenever the ambient cardinality is at
most `2^k`. For every neutral-free subtable the unique execution returns
its balanced decomposition. This instantiates the terminal flag solver's
splitter and discharges its remaining preprocessing hypothesis.
-/

open Coordinates
variable {l r : List V} {mate : V → V} {xs : List V} {T : Seg V}
    {v : V} {f g : V → K}
variable [Fintype V] [DecidableEq K]
    {P Q L R : List (Site V K)} {m' : ℕ} {c : Measured (Fork V K)}


def budget (k : ℕ) := 7*rate k+10

def splitter (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) : TF.Splitter V K :=
  fun A => Fresh d h B k A.zone

theorem fresh (d : Axis V) (w : Clean h B s) (e : s.card ≤ 2^k) :
    ∃ P n, Fresh d h B k s P n ∧ Slice h B s P ∧ n ≤ 7*rate k*s.card^2+10 :=
  (complete d w e).2

theorem Fresh.correct (z : Fresh d h B k s P n) (w : Clean h B s) (e : s.card ≤ 2^k) :
    Slice h B s P ∧ n ≤ 7*rate k*s.card^2+10 := by
  obtain ⟨Q,m,g,t,b⟩ := fresh d w e
  obtain ⟨rfl,rfl⟩ := z.same g
  exact ⟨t,b⟩

omit [Fintype V] in
theorem determined (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) :
    TF.Determined (splitter d h B k) := fun p q => Fresh.same p q

theorem splits (d : Axis V) (h : V → V) (B : Matrix V V K) (e : Fintype.card V ≤ 2^k) :
    TF.Splits h B (splitter d h B k) (budget k) := by
  constructor
  · intro A w _ _
    obtain ⟨P,n,g,_,_⟩ := fresh d w ((card_le_univ _).trans e)
    exact ⟨P,n,g⟩
  intro A w _ u P n v
  obtain ⟨x,y⟩ := Fresh.correct v w ((card_le_univ _).trans e)
  refine ⟨x,?_⟩
  unfold budget
  rw [add_mul]
  exact y.trans (Nat.add_le_add_left (by nlinarith) _)

theorem solve (d : Axis V) {A : Site V K} (w : Clean h B A.zone) (a : A.Active h B)
    (e : Fintype.card V ≤ 2^k) :
    TF.Solves h B (splitter d h B k) TF.standardOrder (budget k) k A :=
  TF.solve d w a ((card_le_univ _).trans e) (splits d h B e)

end FastLDMI.Arms.DNS
