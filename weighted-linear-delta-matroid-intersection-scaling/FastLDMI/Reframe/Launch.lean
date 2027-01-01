import FastLDMI.Reframe.Replay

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

def update (v : Axis V) (M : ℕ) (T : MM.Kernels) (s : Fin k → Event V K)
    (Y : Stripe V K) (D : Finset V) (x : List (Event V K)) (A : Matrix V V K)
    (p : Prefer.Packet V K k) := do
  let y ← ref p.labels
  let a ← ref p.actions
  let B ← Conjugate.run v M T D x y A
  replay v T s Y a y B

def cost (B C ε : ℝ) (H n M β R p u : ℕ) :=
  2+(2+(Conjugate.fee B C ε H n M β R p u + 1 + replayFee n M β R))

include r fuel sw z cap len in
theorem update_ok (p : Prefer.Packet V K k) (b : Prefer.Ready w Q p) :
    (update v M T s (Response.began w Q) D (List.ofFn s) (Table.inBasis (w.L k) (-P.mat)) p).Ensures
      (Rebuilt P Q D X (w.L k)) (cost b₁ c₁ ε H v.len M β R D.card u) := by
  obtain ⟨q,N,h,b,t⟩ := b
  have a := matrix_ok r fuel h sw z t cap len
  unfold update cost
  apply local_read
  apply local_read
  rw [b]
  apply Pulse.fixed a.1 a.2
  exact replay_ok fuel h sw z cap len

def launch (v : Axis V) (M : ℕ) (T : MM.Kernels) (pos : 0 < v.len)
    (s : Fin k → Event V K) (x : List (Event V K)) (y : Stripe V K) (p : V → V)
    (A B : Matrix V V K) (D : Finset V) (L : Matrix V V K) := do
  let e ← Forward.numbering v
  let b ← Ground.Code.prepare v p B D y
  let W ← Prefer.run v e s pos T b p A D
  let Y ← ref b.stripe
  update v M T s Y D x L W

def price (B C ε : ℝ) (H n M β R p u : ℕ) :=
  660*(n+1)^2 + Prefer.fee B C ε H n n M (R*M) p + cost B C ε H n M β R p u

include r fuel sw z cap len in
theorem launch_ok :
    (launch v M T r.pos s (List.ofFn s) (w.x 0) P.mate P.mat Q.mat D
      (Table.inBasis (w.L k) (-P.mat))).Ensures (Rebuilt P Q D X (w.L k))
      (price b₁ c₁ ε H v.len M β R D.card u) := by
  have cut : Ridge.Short s := by
    apply Ridge.short_of_trimmed (n:=Fintype.card V+1) w _ (Nat.lt_succ_self _)
    rw [z]
    exact Ridge.trimmed sw.normal (fun _ => trivial)
  let e := (Forward.numbering v).val
  have c : (Response.limits e s).Bounded (R*M) := by
    intro i; simpa [MM.Schur.mask] using cap (e.symm i)
  have i := Prefer.run_spec (r.reduce len) sw.pivot.toSwitch w e c cut v
  have y : (Ground.Code.prepare v P.mate Q.mat D (w.x 0)).val = Redo.base w Q :=
    Ground.Code.prepare_val v (Response.leaves w sw.pivot.toSwitch)
  unfold launch
  apply Ensures.mono (n:=2+24*(v.len+1)^2+1+(620*(v.len+1)^2+1+
    (Prefer.fee b₁ c₁ ε H v.len k M (R*M) D.card+1+(2+
      cost b₁ c₁ ε H v.len M β R D.card u))))
  · apply after_time (Forward.numbering_le v)
    apply Pulse.fixed y (Ground.Code.prepare_time ..)
    apply i.then_do
    intro p b
    apply local_read
    exact update_ok r fuel sw z cap len p b
  have hi : Prefer.fee b₁ c₁ ε H v.len k M (R*M) D.card ≤
      Prefer.fee b₁ c₁ ε H v.len v.len M (R*M) D.card := by
    unfold Prefer.fee Tier.Forced.calcFee Tier.Forced.rate
    gcongr
  unfold price
  linarith only [hi,show 0 < (v.len+1)^2 by positivity]

end
end FastLDMI.Reframe
