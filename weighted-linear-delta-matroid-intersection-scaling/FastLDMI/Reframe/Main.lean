import FastLDMI.Reframe.Launch
import FastLDMI.Reframe.Bound

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Reframe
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
open Conjugate
variable {x : Store V K}
variable (r : Redo.Scale T ε S Y b₁ c₁ v.len v.len H (R*M) M u d)
  (fuel : Scant.Setup T.thin K v v M β R) (h : Fold.Schedule w Q g π N₀)
  (sw : Exchange P Q D X (w.L k)) (z : w.x k = stripe X)
  (q : ∀ i, ¬ Mark s D i → Veil.act (Fold.labels s g π i) = Veil.act (s i))
  (cap : Meter.Cap M univ X ((R-1)*M)) (len : k ≤ v.len)

def tape (v : Axis V) (M : ℕ) (T : MM.Kernels) (pos : 0 < v.len)
    (p : V → V) (A B : Matrix V V K) (D : Finset V) (L : Matrix V V K)
    (x : Stripe V K × List (Event V K)) := do
  let y ← Pulse.fst x
  let l ← Pulse.snd x
  let s ← vector l
  launch v M T pos s l y p A B D L

def run (v : Axis V) (M : ℕ) (T : MM.Kernels) (pos : 0 < v.len)
    (p : V → V) (A B : Matrix V V K) (D : Finset V) (X : Store V K) (L : Matrix V V K) := do
  let x ← unroll v X
  tape v M T pos p A B D L x

def fee (B C ε : ℝ) (H n M β R p u : ℕ) :=
  200*(n+1)^2 + price B C ε H n M β R p u

include r fuel cap in
theorem tape_ok (ex : Exchange P Q D X L) (x : Stripe V K × List (Event V K))
    (e : ∃ Z, Extracted P D x.1 Z x.2 (stripe X) L) (l : x.2.length ≤ v.len) :
    (tape v M T r.pos P.mate P.mat Q.mat D (Table.inBasis L (-P.mat)) x).Ensures
      (Rebuilt P Q D X L) (16*(v.len+1)^2 + price b₁ c₁ ε H v.len M β R D.card u) := by
  obtain ⟨_,y⟩ := e
  obtain ⟨w,h,_,m,z⟩ := y.path
  have c := fit w m cap (by have := fuel.scale;omega)
  have t := launch_ok r fuel (w:=w) (z.symm ▸ ex) m c l
  rw [List.ofFn_get,h,z] at t
  unfold tape
  apply Ensures.mono (n:=2+1+(2+1+(4+x.2.length*7+1+price b₁ c₁ ε H v.len M β R D.card u)))
  · apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    apply Pulse.fixed (vector_val x.2) (vector_time x.2).le
    exact t
  linarith only [l,Nat.zero_le v.len,Nat.zero_le (v.len^2)]

include r fuel cap in
theorem run_ok (ex : Exchange P Q D X L) :
    (run v M T r.pos P.mate P.mat Q.mat D X (Table.inBasis L (-P.mat))).Ensures
      (Rebuilt P Q D X L) (fee b₁ c₁ ε H v.len M β R D.card u) := by
  obtain ⟨x,n,b⟩ := Unroll.verified v ex.pivot ex.forest
  unfold run
  apply after_le b (m:=16*(v.len+1)^2 + price b₁ c₁ ε H v.len M β R D.card u)
  · unfold fee
    linarith only [show 0 < (v.len+1)^2 by positivity]
  exact tape_ok r fuel cap ex _ x (n.trans_eq v.length_eq.symm)

end
end FastLDMI.Reframe
