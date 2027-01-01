import FastLDMI.Conjugate.Middle

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Conjugate
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}
open Peel Crossing
variable {J : Finset (Fin k)} {a b : Fin k} {U : Finset V} {v : Axis V}
variable {N₀ : ℕ → Matrix V V K} {π : ℕ → V → ℤ} {g : Fin k → Action V K}
  {X : Store V K}
open Fold
local notation "ticket" => (Fold.labels s g π)
local notation "entries" => (Fold.expose v (Response.began w Q) s g (sheet s g π N₀ Q))
open Pulse
variable [DecidableEq K] {ε S Y b₁ c₁ : ℝ} {β R M H u p d : ℕ} {T : MM.Kernels}
variable (r : Redo.Scale T ε S Y b₁ c₁ v.len v.len H (R*M) M u d)
  (fuel : Scant.Setup T.thin K v v M β R) (h : Fold.Schedule w Q g π N₀)
  (φ : PivotAt P Q X.q D) (f : Forest P All X (w.L k)) (z : w.x k = stripe X)
  (q : ∀ i, ¬ Mark s D i → Veil.act (Fold.labels s g π i) = Veil.act (s i))
  (cap : Bounded s (R*M)) (len : k ≤ v.len)

def Spread (s : Fin k → Event V K) (D : Finset V) (p : ℕ) :=
  ∃ c, Width s D c ∧ (∑ a, c a) ≤ p

def partCost (M n β R p : ℕ) := Wipe.fee M n β R p

include fuel cap len in
theorem start (w : Path P D s) (sh : Ridge.Short s) (ov : Spread s D p) :
    (Peel.both T.thin v M (M^2) false D 0 v.len (List.ofFn s)
      (Table.inBasis (w.L k) (-P.mat))).Ensures (· = Table.inBasis (remainder w v) (-P.mat))
      (partCost M v.len β R p) := by
  have q := both_val fuel (Wipe.ofFn_cost w cap sh ov len) false 0 v.len
    (Table.inBasis (w.L k) (-P.mat))
  exact q.post fun _ e => e.trans (source w v)

include fuel cap len h φ f z q in
theorem finish (ov : Spread entries D p) :
    (Peel.both T.thin v M (M^2) true D 0 v.len (List.ofFn ticket)
      (Table.inBasis (Ground.turn D (remainder w v)) (-Q.mat))).Ensures
      (· = Fold.form N₀ (-Q.mat) k) (partCost M v.len β R p) := by
  have m := h.apply_new v φ f z fuel cap len ov (Table.inBasis (Ground.turn D (remainder w v)) (-Q.mat))
  exact m.post fun _ e => e.trans (target h φ f z q)

def run (v : Axis V) (M : ℕ) (T : MM.Kernels) (D : Finset V)
    (x y : List (Event V K)) (A : Matrix V V K) := do
  let seed ← ref T.thin
  let t ← ref v.len
  let n ← External.sq M
  let B ← Peel.both seed v M n false D 0 t x A
  let C ← middle v T D B
  Peel.both seed v M n true D 0 t y C

def fee (B C ε : ℝ) (H n M β R p u : ℕ) :=
  32 + 2*partCost M n β R p + cost B C ε n M H p u

include r fuel cap len h φ f z q in
theorem run_ok (sh : Ridge.Short s) (a : Spread s D D.card) (b : Spread entries D D.card) :
    (run v M T D (List.ofFn s) (List.ofFn ticket) (Table.inBasis (w.L k) (-P.mat))).Ensures
      (· = Fold.form N₀ (-Q.mat) k) (fee b₁ c₁ ε H v.len M β R D.card u) := by
  have i := start fuel cap len w sh a
  have j := inner r φ w
  have l := finish fuel h φ f z q cap len b
  unfold run
  apply Ensures.mono (n:=2+(2+(16+1+(partCost M v.len β R D.card+1+
    (cost b₁ c₁ ε v.len M H D.card u+1+partCost M v.len β R D.card)))))
  · apply local_read; apply local_read
    apply Pulse.fixed (External.sq_val M) (External.sq_le M).le
    apply Pulse.fixed i.1 i.2
    apply Pulse.fixed j.1 j.2
    exact l
  unfold fee;omega

end
end FastLDMI.Conjugate
