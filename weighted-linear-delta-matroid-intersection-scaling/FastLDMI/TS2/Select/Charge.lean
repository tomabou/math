import FastLDMI.TS2.Oracle.Pairs

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Select

open Oracle Recursive
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] [DecidableEq K] {m n k c l N C : ℕ}
    {w : Fin m → ℕ} {Q : Fin n → Finset (Labels m)}
    {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f y : Fin m → K}
    {X : Matrix (Fin n) (Fin m) K} {P : Front.Picks (Fin n) K m}
    {D : Finset (Fin m)} {R : Finset (Fin n)}
    {o : Axis (Fin n)} {a : Axis (Fin m)}
    {i : Fin n} {j : Fin P.length} {u b : Fin m}

def prices (Q : Fin n → Finset (Labels m)) (w : Fin m → ℕ) (N : ℕ) :=
  fun i => min (Compress.score w (extract (Q i))) N

theorem prices_of_success (v : Projection.Limit s w N) (t : s.Success B f (extract (Q i)) y) :
    prices Q w N i = Compress.score w (extract (Q i)) :=
  min_eq_left (v.sum _ (Compress.pairProbe.mp t).1)

def amount (a : Axis (Fin m)) (w : Fin m → ℕ) (D : Finset (Labels m)) := do
  let d ← Pulse.mask a fun i => Pulse.bit D (inr i)
  Pulse.sumOn a d (read w)

theorem amount_val (a : Axis (Fin m)) (w : Fin m → ℕ) (D : Finset (Labels m)) :
    (amount a w D).val = Compress.score w (extract D) := by
  have v : (Pulse.mask a fun i => Pulse.bit D (inr i)).val = extract D := by
    ext i; simp [Pulse.mask_val,Pulse.bit,Oracle.extract]
  rw [amount,bind_val,v,Pulse.sumOn_val];rfl

theorem amount_time (a : Axis (Fin m)) (w : Fin m → ℕ) (D : Finset (Labels m)) :
    (amount a w D).time ≤ 8+a.len*26 := by
  have b := Pulse.mask_le a (p:=fun i => Pulse.bit D (inr i)) (n:=3) (fun _ => le_rfl)
  have q := Pulse.sumOn_le a (Pulse.mask a fun i => Pulse.bit D (inr i)).val
    (f:=read w) (n:=3) (fun _ => le_rfl)
  rw [amount,bind_time];omega

def charge (a : Axis (Fin m)) (o : Axis (Fin n)) (w : Fin m → ℕ)
    (Q : Fin n → Finset (Labels m)) (N : ℕ) := tab o fun i => do
  let d ← read Q i
  let c ← amount a w d
  Pulse.low c N

theorem charge_val (a : Axis (Fin m)) (o : Axis (Fin n)) (w : Fin m → ℕ)
    (Q : Fin n → Finset (Labels m)) (N : ℕ) :
    (charge a o w Q N).val = prices Q w N := by
  simp [charge,Select.prices,tab_val,Pulse.read,Pulse.low,amount_val]
  rfl

theorem charge_time (a : Axis (Fin m)) (o : Axis (Fin n)) (w : Fin m → ℕ)
    (Q : Fin n → Finset (Labels m)) (N : ℕ) :
    (charge a o w Q N).time ≤ 4+n*(22+m*26) := by
  refine (tab_le o (n:=18+a.len*26) ?_).trans ?_
  · intro i
    have t := amount_time a w (Q i)
    simp only [bind_time,Pulse.read,Pulse.low]
    omega
  rw [Axis.length_eq,Axis.length_eq,Fintype.card_fin,Fintype.card_fin]
  linarith

end Select

end
end FastLDMI.TS2
