import FastLDMI.Global.Clay.Gift

/-! # The adaptive packet emitter at one positive edge -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K}  {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ}

    {Z : V → Spoke.Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}
    {ι : V → W} {d : List U} {D' : List (W → K)} {i' j' p : U} {F' : Matrix W V K}
    {w₀ : Sheet V U W K} {solver : Heavy.Solver U K}
    {ω : Axis W} {p₀ : Press.Layout U W} {src : (U → K) → ℕ → K}


def accept (a : Axis U) (v : Axis V) (ω : Axis W) (solver : Heavy.Solver U K)
    (w : Sheet V U W K) (D : List (W → K)) (Z : V → Spoke.Cell V K) := do
  let _ ← ref w.k
  let _ ← ref w.e
  let _ ← ref w.ind
  let _ ← ref w.k
  let _ ← ref w.b
  let _ ← ref w.x
  let _ ← ref w.x.m
  let _ ← ref w.x.q
  let _ ← ref w.φ
  let _ ← ref w.len
  let _ ← ref w.sons
  let _ ← ref w.side
  let _ ← ref w.pool
  let _ ← ref w.live
  let _ ← ref w.back
  let y ← consult a v w solver Z D
  imprint a v ω w Z y

def price (N γ H n m : ℕ) := fee γ H*n + 1400*(N+1)*(γ+1)*(m+1)

theorem price_le {v N n : ℕ} (t : v ≤ N) (h : n ≤ N) (γ L m : ℕ) :
    31+base v n m γ L+premium v N n m γ ≤ price N γ L n m := by
  unfold base premium price
  nlinarith only [t,h,Nat.mul_le_mul_right (m+1) h,Nat.mul_le_mul_right (γ*(m+1)) h,
    Nat.zero_le (N*γ*m),Nat.zero_le (N*m),Nat.zero_le (N*γ),Nat.zero_le (γ*m),
    Nat.zero_le m,Nat.zero_le N,Nat.zero_le γ]

variable (v₀ : Good γ C h ι w₀) (a₀ : Branch P (inside C) h q M w₀.len w₀.φ w₀.x L)
    (r₀ : Badge.Ready P (inside C) w₀.x L X)
    (alt : Alt P.mat) (honest : Honest P) (ev : EvenLegal P)
    (d₀ : Spoke.Range γ H C w₀.x.m X Z)
    (vs : Visible C ι F' X)
    (sol : Heavy.Solves solver γ)
include v₀ a₀ r₀ alt honest ev d₀ vs sol

theorem accept_ok (a : Axis U) (v : Axis V) (ω : Axis W) (hv : v.len ≤ ω.len) :
    (accept a v ω solver w₀ (packets P F' ι w₀.e w₀.side) Z).Ensures
      (Done γ (H+1) C h w₀ X) (price ω.len γ H C.card w₀.side.length) := by
  have t : C.card ≤ ω.len := (card_le_univ C).trans ((Axis.length_eq v).symm.le.trans hv)
  have u := (consult_ok v₀ a₀ r₀ alt honest ev d₀ vs sol a v).then_do
    (fun _ p => imprint_ok v₀ a₀ r₀ d₀ a v ω t p)
  refine ⟨u.1,?_⟩
  apply le_trans _ (price_le hv t _ _ _)
  unfold accept
  have := u.2
  simp only [bind_time,ref_time] at this ⊢;omega

end
end FastLDMI.Global.Clay
