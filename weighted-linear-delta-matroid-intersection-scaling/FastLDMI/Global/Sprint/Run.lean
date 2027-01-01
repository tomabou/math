import FastLDMI.Global.Sprint.Normalize

/-! # Microprogram for the two matrix and price changes -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Sprint
open Numeric Distance Arbor Tier Polar Gliding Gliding.Canopy
noncomputable section
variable {T W I V K : Type} [Field K] [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq W] [DecidableEq I] [DecidableEq V]
  {B : Numeric.Tree T W} {P : Finset W} {S : Chart T I K}
  {U U' : Store (Axes T I) K} {D : MatrixD (Axes T I) W}
  {A G L : Square T I K} {x y : Store V K} {p : Motion.Decision V K}
  {m N n d j : ℕ} {k : ℤ} {R : V → Prop}
  {X Y H C : Matrix V V K} {M : Polar.Change V K} {Q : Arbor.Input V K}
  {a : Axis W} {v : Axis V} {ε γ : ℝ} {β : MM.Bank}

open Micro Micro.Code Distance.Program

abbrev Work (T I K W : Type) := Distance.Program.Job T W I K × Square T I K

def plain [DecidableEq K] (v : Axis (Axes T I)) (x : Work T I K W) :=
  iterate v (enabled x.1) mate (x.1.1,x.2) 2

def runTwo (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (K : Type)
    [Field K] [DecidableEq K] :
    Micro.Code K (402000*(v.len+1)^2) (plain (W:=W) (K:=K) v) := by
  let A := Work T I K W
  let w := input K A
  let x := w.first.first.pair w.last
  let g := (partners v K A).pair (x.pair (w.first.seq (mark t a v K)))
  let j := input K (Job (Axes T I) K)
  let k := tickCode v K
  let h := j.first.pair (k.pair j.last.last)
  exact (g.seq (h.seq k)).cap (by simp only [Micro.Atom.time]; nlinarith)

variable [DecidableEq K] {v₀ : Axis (Axes T I)}

def run (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Work T I K W) := do
  let y ← Pulse.eval (runTwo t a v K) x
  retouch v β y

def allowance (γ ε : ℝ) (N : ℕ) :=
  (20000*Gliding.Weak.fare γ ε N+8500000)*(N+1)^2

theorem allowance_le (r : n ≤ N) (γ ε : ℝ) : 
    1+402000*(n+1)^2+1+(20000*Gliding.Weak.fare γ ε N+8000000)*(N+1)^2 ≤
      allowance γ ε N := by
  have z := Nat.pow_le_pow_left (Nat.add_le_add_right r 1) 2
  unfold allowance
  nlinarith

theorem run_ok (f : Flight.Fleet β ε γ) (u : 0 < v₀.len) (r : v₀.len ≤ N)
    (t : Axis T) (a : Axis W) (x : Work T I K W)
    (h : Tracks n (plant S) U 2 (plain v₀ x)) (alt : Alt S.mat) :
    (run t a v₀ β x).Ensures
      (Reoriented n (plant S) (plain v₀ x).1 (plain v₀ x).2)
      (allowance γ ε N) := by
  obtain ⟨⟨X,w,_⟩,l,_⟩ := h
  obtain ⟨b,c⟩ := retouch_ok f u r w alt l (plain v₀ x).2
  have p := Pulse.eval_le (runTwo t a v₀ K) x
  refine ⟨b,?_⟩
  rw [run,Pulse.bind_time]
  have z := Nat.add_le_add (Nat.add_le_add_right p 1) (c.trans (patches_le r γ ε))
  exact z.trans (allowance_le r γ ε)

end
end FastLDMI.Global.Sprint
