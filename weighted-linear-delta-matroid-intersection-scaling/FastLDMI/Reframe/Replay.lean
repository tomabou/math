import FastLDMI.Reframe.Switch
import FastLDMI.RidgeTag.Main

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
  (cap : Bounded s (R*M)) (len : k ≤ v.len)

abbrev State (V K : Type) := Store V K × Matrix V V K

def Rebuilt (P Q : Input V K) (D : Finset V) (X : Store V K) (L : Matrix V V K) (y : State V K) :=
  ∃ N, Assembled P Q D X.toBed y.1 L N ∧ y.2 = Table.inBasis N (-Q.mat) ∧
    Tier.Normal (Fintype.card V+1) .empty All y.1 ∧
    (∀ i j, Stability.joint y.1 i j = Stability.joint X i j) ∧
    (RidgeTag.Prior P D → RidgeTag.Children Q All D y.1 N)

def replay (v : Axis V) (T : MM.Kernels) (s : Fin k → Event V K) (Y : Stripe V K)
    (a : Fin k → Action V K) (y : List (Event V K)) (A : Matrix V V K) := do
  let b ← ref T.thin
  let t ← Thaw.restore b v y A
  let Z ← Replay.Code.run v s a Y t
  Pulse.join Z A

def replayFee (n M β R : ℕ) := 2 + (Thaw.cost M β R + 1 + (160*(n+1)^2 + 1 + 4))

include fuel h sw z cap len in
theorem replay_ok :
    (replay v T s (Response.began w Q) g (List.ofFn ticket)
      (Fold.form N₀ (-Q.mat) k)).Ensures (Rebuilt P Q D X (w.L k))
      (replayFee v.len M β R) := by
  have b : Bounded s (R*M) := cap
  have c := h.contacts v sw.pivot sw.forest z fuel b len
  unfold replay replayFee
  apply local_read
  apply Pulse.fixed c.1 c.2
  apply after_time (Replay.Code.time _ _ _ _ _ len)
  exact ⟨⟨_,h.top v z,rfl,h.normal v,h.geometry v sw.pivot sw.forest z,
    fun pr => RidgeTag.result pr h v z sw.pivot sw.forest⟩,le_rfl⟩

include r fuel h sw z q cap len in
theorem matrix_ok :
    (Conjugate.run v M T D (List.ofFn s) (List.ofFn ticket)
      (Table.inBasis (w.L k) (-P.mat))).Ensures (· = Fold.form N₀ (-Q.mat) k)
      (Conjugate.fee b₁ c₁ ε H v.len M β R D.card u) := by
  have cut : Ridge.Short s := by
    apply Ridge.short_of_trimmed (n:=Fintype.card V+1) w _ (Nat.lt_succ_self _)
    rw [z]
    exact Ridge.trimmed sw.normal (fun _ => trivial)
  obtain ⟨a,l,m,_⟩ := h.result v sw.pivot sw.forest z
  exact Conjugate.run_ok r fuel h sw.pivot sw.forest z q (cap) len cut
    (sw.before w z rfl) (sw.after (h.top v z) a l m)

end
end FastLDMI.Reframe
