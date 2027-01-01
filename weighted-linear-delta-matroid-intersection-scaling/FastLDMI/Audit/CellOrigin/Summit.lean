import FastLDMI.Audit.CellOrigin.Isolated
import FastLDMI.Summit.Pivot
import FastLDMI.Global.Join.Geometry

/-!
# Substituting private scratch in the actual high pivot

The theorem applies to every input of the high pivot at public dimensions,
without an assumption on the number of unrolled events, the charts, or
the subsequent choices of the threshold tests.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

namespace Isolated

variable [DecidableEq K]
open Polar Replay Fold Conjugate

def launch (v : Axis V) (M : ℕ) (T : MM.Kernels) (pos : 0 < v.len)
    (s : Fin k → Event V K) (x : List (Event V K)) (y : Stripe V K) (p : V → V)
    (A B : Matrix V V K) (D : Finset V) (L : Matrix V V K) := do
  let e ← paid (Forward.numbering v)
  let b ← paid (Ground.Code.prepare v p B D y)
  let W ← paid (Prefer.run v e s pos T b p A D)
  let Y ← paid (Pulse.ref b.stripe)
  update v M T s Y D x L W

theorem launch_fits (v : Axis V) (M : ℕ) (T : MM.Kernels) (pos : 0 < v.len)
    (s : Fin k → Event V K) (x : List (Event V K)) (y : Stripe V K) (p : V → V)
    (A B : Matrix V V K) (D : Finset V) (L : Matrix V V K) (size : 4 ≤ v.len) :
    Fits (launch v M T pos s x y p A B D L) (Reframe.launch v M T pos s x y p A B D L) := by
  unfold launch Reframe.launch
  apply Fits.seq (lifted _); intro e
  apply Fits.seq (lifted _); intro b
  apply Fits.seq (lifted _); intro W
  apply Fits.seq (lifted _); intro Y
  exact update_exact v M T s Y D x L W size

def run (v : Axis V) (M : ℕ) (T : MM.Kernels) (pos : 0 < v.len)
    (p : V → V) (A B : Matrix V V K) (D : Finset V) (X : Store V K) (L : Matrix V V K) := do
  let x ← paid (unroll v X)
  let y ← paid (Pulse.fst x)
  let l ← paid (Pulse.snd x)
  let s ← paid (vector l)
  launch v M T pos s l y p A B D L

theorem run_fits (v : Axis V) (M : ℕ) (T : MM.Kernels) (pos : 0 < v.len)
    (p : V → V) (A B : Matrix V V K) (D : Finset V) (X : Store V K) (L : Matrix V V K)
    (size : 4 ≤ v.len) :
    Fits (run v M T pos p A B D X L) (Reframe.run v M T pos p A B D X L) := by
  unfold run Reframe.run Reframe.tape
  apply Fits.seq (lifted _); intro x
  apply Fits.seq (lifted _); intro y
  apply Fits.seq (lifted _); intro l
  apply Fits.seq (lifted _); intro s
  exact launch_fits v M T pos s l y p A B D L size

open LDMI.Check Global Global.Marked
variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]

def pivot (kern : MM.Kernels) (v : Axis (Axes T I)) (M R : ℕ) (pos : 0 < v.len)
    (X : Store (Axes T I) K) (G : Square T I K) (B : Mat (Axes T I) K)
    (_ : Finset T) (p : Pay T I) (A : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) (q : Pay T I) : Trace (Marked.State T I K) := do
  let μ ← paid (Summit.pairs v)
  let D ← paid (Forward.selectedAxes v t d)
  let r ← paid (Summit.flip v p D)
  let z ← run v M kern pos μ (Matrix.of B) (Matrix.of A) D X G
  let Y ← paid (Pulse.fst z)
  let H ← paid (Pulse.snd z)
  paid (Dell.run kern v M R D μ r q Y H)

theorem pivot_fits (kern : MM.Kernels) (v : Axis (Axes T I)) (M R : ℕ) (pos : 0 < v.len)
    (X : Store (Axes T I) K) (G : Square T I K) (B : Mat (Axes T I) K)
    (l : Finset T) (p : Pay T I) (A : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) (q : Pay T I) (size : 4 ≤ v.len) :
    Fits (pivot kern v M R pos X G B l p A t d q)
      (Summit.pivot kern v M R pos X G B l p A t d q) := by
  unfold pivot Summit.pivot
  apply Fits.seq (lifted _); intro μ
  apply Fits.seq (lifted _); intro D
  apply Fits.seq (lifted _); intro r
  apply Fits.seq (run_fits _ _ _ _ _ _ _ _ _ _ size); intro z
  apply Fits.seq (lifted _); intro Y
  apply Fits.seq (lifted _); intro H
  exact lifted _

theorem dimension (m i : ℕ) (room : 2*i+2 ≤ m) : 4 ≤ (Global.both m i).len := by
  rw [LDMI.Axis.length_eq]
  simp only [Point,Axes,Term,Fintype.card_sum,Fintype.card_fin,Numeric.Entry.Code.width]
  omega

theorem public_pivot (i : ℕ) (kern : MM.Kernels) (M R : ℕ)
    (pos : 0 < (Global.both (rows i) i).len)
    (X : Store (Point (rows i) i) K) (G : Square (Term (rows i) i) (Fin i) K)
    (B : Mat (Point (rows i) i) K) (l : Finset (Term (rows i) i))
    (p : Pay (Term (rows i) i) (Fin i)) (A : Mat (Point (rows i) i) K)
    (t : Finset (Term (rows i) i)) (d : Finset (Fin i)) (q : Pay (Term (rows i) i) (Fin i)) :
    let v := Global.both (rows i) i
    Fits (pivot kern v M R pos X G B l p A t d q)
      (Summit.pivot kern v M R pos X G B l p A t d q) :=
  pivot_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dimension (rows i) i le_rfl)

end Isolated

end
end FastLDMI.Audit.CellOrigin
