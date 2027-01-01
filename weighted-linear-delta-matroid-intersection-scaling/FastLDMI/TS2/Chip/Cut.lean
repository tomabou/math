import FastLDMI.TS2.Chip.Rim

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Chip

open Compress
open Pulse (fill fill_val fill_time cell cell_val cell_time read ref put roll tab
  bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n m l k : ℕ} {L M : List V} {w : V → ℕ} {x y h : V}
    {B : Matrix V V K} {s : Slots V} {f : V → K}
    {d : Axis V} {e : Fin m → V} {R : Finset V}
    {P : Front.Picks V K (m+2)}

variable [Fintype V]

variable {α : MM.Seed} {c : ℕ}

def select (d : Axis V) (α : MM.Seed) (s : Slots V) (h x : V) (get : Read V K)
    (f : V → K) (w : V → ℕ) (e : Fin m → V) := do
  let o ← outside d s h x
  let A ← sample d e get f x o
  let L ← arms d s h
  let t ← Pulse.plus d.len 1
  let P ← Front.choose α A w t d.len L
  Pulse.join A P

theorem select_val (u : Front.Fit α K (m+2) c) (d : Axis V) (s : Slots V) (h x : V)
    {get : Read V K} (r : Sensor B get) (f : V → K) (g : ∀ i, w i ≤ d.len) (e : Fin m → V) :
    let X := select d α s h x get f w e
    X.val.1 = signature s h e B f x ∧ Good s h e B f w x X.val.2 ∧
    X.time ≤ 88+d.len*(140+(m+2)*100)+(400+c)*(d.len+(m+2))*(m+2) := by
  have a : (arms d s h).val.Nodup := positions_nodup ..
  have l : (arms d s h).val.length ≤ d.len := by
    rw [arms,positions_val]
    exact List.length_filter_le ..
  obtain ⟨q,b⟩ := Front.choose_ok u a (fun i _ => Nat.lt_succ_of_le (g i)) l (signature s h e B f x)
  rw [arms_val] at q
  have n : (outside d s h x).val = decide (x ∈ Rim s h) := by
    exact Bool.eq_iff_iff.mpr ((outside_val d s h x).trans decide_eq_true_iff.symm)
  have u₀ := outside_time d s h x
  have i := sample_time d e r f x (decide (x ∈ Rim s h))
  have j := arms_time d s h
  simp only [select,bind_time,bind_val,Pulse.plus,n,sample_val d e r,Pulse.join]
  unfold signature at b
  refine ⟨rfl,q,?_⟩
  have t := Nat.mul_le_mul_right (m+2) (Nat.mul_le_mul_left (400+c) (Nat.add_le_add_right l (m+2)))
  simp only [Nat.succ_eq_add_one] at b
  linarith

end Chip

end
end FastLDMI.TS2
