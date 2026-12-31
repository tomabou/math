import Rank2.OnlineExtension.Contract
import Rank2.Online.Storage

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

/-- The extension stage receives an explicit finite subfield and an
enumeration without duplicates. Its input includes the cardinal as
well as the characteristic and extension degree, so evaluating a
large natural power is not part of constructing its arguments. -/
abbrev Lift := ∀ {K : Type} [Field K] [DecidableEq K] (d m p e q : ℕ),
  p.Prime → CharP K p → 0 < e → q = p^e → q < d →
  (z : Vector K q) → Function.Bijective z.get →
  Solver d m → Buf m K → Run (ℕ × Support m)

def Tower (t : Lift) (C r : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [DecidableEq K] (d m p e q : ℕ)
    (hp : p.Prime) (hc : CharP K p) (he : 0 < e) (hq : q = p^e) (hd : q < d)
    (z : Vector K q) (hz : Function.Bijective z.get)
    (f : Solver d m) {full : Bool} {w : ℕ} {peak : ℕ → ℕ},
    Solves f full w peak → ∀ B : Basic m K,
      let u := t d m p e q hp hc he hq hd z hz f B.buf
      UniformDense.Post u (C*(d+m^2+w)*limit d^r) (peak 0) (Keeps full B)

theorem Solves.special {f : Solver d m} {peak : ℕ → ℕ} (h : Solves f full w peak)
    [Field K] [DecidableEq K] (z : Vector K d) (B : Basic m K)
    (hz : Function.Injective z.get) :
    UniformDense.Post (f (fun _ => 0) z B.buf) w (peak 0) (Keeps full B) :=
  h.ok (g:=none) (b:=0) (z:=z)
    ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩ ⟨hz,fun _ => Nat.zero_le _⟩

def TowerReady : Prop := ∃ (t : Lift) (C r : ℕ), Tower t C r

end Rank2.OnlineExtension
