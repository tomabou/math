import Rank2.Forest.Renewal

/-! Calling the quadratic avoidance routine on all forest edges. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Activation
open Internal Code Run Fast Polynomial

variable {m d c w h t : ℕ} {K : Type} [Field K] [DecidableEq K]
    {C : Mid m K} {b r : Right m K} {g : Gauge K}
    {A : Wire} {x : A K}
    {f : Bank A (Line m) (Line m)} {B R : Bank A (Line m) Unit}
    {Z : Code A (Point d)} {z : Fin d → K}
    {q : Avoid d (m*4) 2} {P : ℕ[X]}

def move (p : Fin m → Fin m) (Z : Code A (Point d))
    (f : Bank A (Line m) (Line m)) (B R : Bank A (Line m) Unit)
    (q : Avoid d (m*4) 2) : Code A Scalar :=
  .keep (.tab fun i => .addr (p i))
    (choose (.seq .fst Z) (Forecast.setup p f B) (Forecast.setup p f R) q)

def moveW (m w t : ℕ) := m*3 + (prepareWork m w+t)

def moveH (P : ℕ[X]) (m c h : ℕ) :=
  max (max c (prepareHeight h)) (P.eval (c+m*4+prepareHeight h))

theorem moved (p : Fin m → Fin m) (hq : Avoids q t P) (hz : Stage.Alphabet g c z)
    (hZ : Meets (Z.run (height g) x) z 0 c)
    (hf : Delivers g f x C w h) (hb : Delivers g B x b w h)
    (hr : Delivers g R x r w h) (hw : 1 ≤ w) :
    ∃ y : K, Meets ((move p Z f B R q).run (height g) x) y
      (moveW m w t) (moveH P m c h) ∧ height g y ≤ c ∧ Sweep p C b r y := by
  have hc := Cost.table (fun i => Cost.addr g x (p i))
  rw [Fintype.card_fin] at hc
  have he : Meets ((Code.seq (.fst (B := PathCode.Parent m)) Z).run (height g) (x,p)) z 0 c :=
    (seq_meets (⟨rfl,le_rfl,le_rfl⟩ :
      Meets ((Code.fst (A := A) (B := PathCode.Parent m)).run (height g) (x,p)) x 0 0) hZ).weaken
      le_rfl (max_le (Nat.zero_le c) le_rfl)
  obtain ⟨y,hy,⟨i,hi⟩,hs⟩ := choose_meets hq hz he
    (Forecast.setup_ready p hf hb hw) (Forecast.setup_ready p hf hr hw)
  exact ⟨y,(keep_meets hc.run hy).weaken (by unfold moveW; omega)
    (by unfold moveH; omega),hi ▸ hz.2 i,hs⟩

end Rank2.Forest.Activation
