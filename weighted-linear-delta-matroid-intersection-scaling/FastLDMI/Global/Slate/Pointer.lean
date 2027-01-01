import FastLDMI.Global.Slate.Index

/-! # Paying for the directory looks needed at the surface -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Slate
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Depot.Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}

    {R₀ R₁ : Register V W K} {p : Plan V W K}
    {S : Finset ℕ} {raw : W → V} {X' : Matrix W V K}


def atHead (R : Register V W K) (fallback : Spoke.Cell V K) (sizes : V → ℕ) (i : V) := do
  let m ← Pulse.read sizes i
  let b ← find R i m
  Pulse.cases b (fun _ => ref fallback) (fun e => ref e.cell)

theorem atHead_time (R : Register V W K) (fallback : Spoke.Cell V K)
    (sizes : V → ℕ) (i : V) :
    (atHead R fallback sizes i).time ≤ 16 := by
  simp only [atHead,bind_time,Pulse.read,find_time,find_val,Pulse.cases]
  cases R i (sizes i) <;> exact le_rfl

def load (v : Axis V) (q : V → ℤ) (h : V) (f : V → ℕ) (R : Register V W K) := do
  let fallback ← Spoke.newborn K v q h
  tab v (atHead R fallback f)

def Reads (γ H : ℕ) (C : Finset V) (m : V → V) (X : Info V K) (R : Register V W K) :=
  ∀ i ∈ sons C m, ∃ e, R i (size C m i) = some e ∧ Fits γ H (part C m i) i X e.cell

theorem newborn_time (v : Axis V) (q : V → ℤ) (h : V) :
    (Spoke.newborn K v q h).time ≤ 14+v.len*11 := by
  have t := tab_le v (p:=fun i => do
      let m ← equal v i h
      test m (fun _ => ref 0) (fun _ => ref 1)) (n:=7) (by
        intro i; simp only [bind_time,equal,test_time,ref_time];split <;> decide)
  simp only [Spoke.newborn,Spoke.mkCell,bind_time,ref_time]; omega

theorem load_ok (v : Axis V) (q : V → ℤ) (h : V)
    (r : Reads γ H C m X R₀) :
    (load v q h (size C m) R₀).Ensures (Spoke.Range γ H C m X) (19+v.len*31) := by
  constructor
  · intro i a
    obtain ⟨e,t,b⟩ := r _ a
    simp only [load,bind_val,tab_val,atHead,Pulse.read,find_val,t,Pulse.cases,ref_val];exact b
  have y := tab_le v (atHead_time R₀ (Spoke.newborn K v q h).val (size C m))
  have := newborn_time (K:=K) v q h
  simp only [load,bind_time];omega

end
end FastLDMI.Global.Slate
