import Rank2.Reduce.Center

/-! Numerical interface for a restart from the saved data, in dimensions
that do not depend on the ambient number of sites. -/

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

open Forest Internal Code Elim
namespace Square
variable {h t r G N b₀ : ℕ} {g : Gauge K} [DecidableEq K]
    {Y Y' : Memory m p} {H L : ℕ[X]} {R R' : EntryTable m p K}
    {u₀ u' : Probe p K} {C' : Mid m K} {z : Fin d → K}
variable {f : Frame m p} {a : Fast.Labels d (2*m)} {j : Station.Project m p}
  {l uW : ℕ} {P₀ : ℕ[X]} {A₀ A₁ : Wire}

def atB (B : Mid m K) (x : Fin m → K) := Transfer.advance B (res B (scales x))
def atR (B : Mid m K) (R : EntryTable m p K) (x : Fin m → K) :=
  moveR B (res B (scales x)) R

structure Held (g : Gauge K) (b : ℕ) (Y : Memory m p) (B : Mid m K)
    (R : EntryTable m p K) (x : Fin m → K) (u : Probe p K) : Prop where
  center : Stage.Bounded g b x
  probe : Small g (Y.allowance b) u
  valid : regular B (scales x)
  stored : Y.Compatible (atB B x) (atR B R x) u

omit [DecidableEq K] in
theorem parked {s : Layout n m} {C : Mid n K} {W : EntryTable n p K} :
    Layout.Parked g b₀ s Y C W x u₀ ↔ Held g b₀ Y (s.core C) (s.right W) x u₀ :=
  ⟨fun h => ⟨h.center,h.probe,h.valid,h.stored⟩,fun h => ⟨h.center,h.probe,h.valid,h.stored⟩⟩

omit [DecidableEq K] in
theorem Held.next (ho : Held g h Y B R x u₀)
    (hs : Station.Result Y Y' g h t (atB B x) (atR B R x) x C' R' y u') :
    C' = atB B y ∧ R' = atR B R y ∧ Held g h Y' B R y u' := by
  obtain ⟨W,hw,rfl,rfl⟩ := hs.shift
  obtain ⟨hr,hc,hd⟩ := Layout.double_shift (of_regular ho.valid) hw R
  refine ⟨hc,hd,fun i => (hs.fresh _).trans (max_le le_rfl (ho.center _)),hs.probe,hr,?_⟩
  unfold atB atR
  rw [←hc,←hd]
  exact hs.fixed.kept

def layer (m G h : ℕ) := phaseH m G h + (m+1)*(2*h+7)

theorem Safe.restart (hf : Safe f w G) (hz : Stage.Alphabet g h z)
    (hb : Small g h B) (hr : Small g h R) (ho : Held g h Y B R x u₀) :
    Cost g (Square.change f) (B,R,x,u₀) (atB B x,atR B R x,x,u₀) (20*w) (layer m G h) ∧
    Station.Ready Y g h (layer m G h) z (atB B x) (atR B R x) x u₀ := by
  have hc := (hf.change hb hr ho.center ho.probe ho.valid).weaken le_rfl
    (Nat.add_le_add_left (Y.allowance_le h) (phaseH m G h))
  exact ⟨hc,hz,ho.stored,hc.left.low,hc.right.left.low,hc.right.right.left.low,ho.probe⟩

def inputH (L : ℕ[X]) (m p G h : ℕ) := h + L.eval (layer m G h+m+p)
def afterH (L H : ℕ[X]) (m p G h : ℕ) :=
  inputH L m p G h + reportH H m G (inputH L m p G h)

abbrev Answer (m p : ℕ) := Both (Station.Center m p) (Flat.Weights m)

structure Answered (g : Gauge K) (h t : ℕ) (Y Y' : Memory m p)
    (B : Mid m K) (R : EntryTable m p K) (y : Fin m → K) (u : Probe p K) (F : Flat m K) : Prop where
  kept : Held g h Y' B R y u
  progress : Y'.potential ≤ Y.potential
  valid : F.Valid
  exact : ∀ v, F.In v ↔ Quiet B R v
  height : ∀ i, height g (F.wt i) ≤ t

end Square
end Rank2.Local
