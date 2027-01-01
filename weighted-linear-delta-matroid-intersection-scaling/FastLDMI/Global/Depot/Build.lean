import FastLDMI.Global.Depot.Counter

/-! # Programming the cache address decoder -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Depot
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}


def aligned {A : Type} (l r : List A) (g : l = r) : Pulse (Fin r.length → A) :=
  g ▸ vector l

theorem aligned_eq {A : Type} (l r : List A) (g : l = r) : aligned l r g = vector r := by
  cases g; rfl

def addresses (v : Axis V) (γ : ℕ) :=
  verified (P:=fun l => l = entries v γ) (enumerate v γ) (enumerate_val v γ)
    (fun l g => aligned l (entries v γ) g)

theorem addresses_val (v : Axis V) (γ : ℕ) :
    (addresses v γ).val = (entries v γ).get := by
  rw [addresses,verified_val,aligned_eq,vector_val]

theorem addresses_time (v : Axis V) (γ : ℕ) :
    (addresses v γ).time ≤ 25+v.len*(34+(v.len.log2+1)*(21+42*γ)) := by
  rw [addresses,verified_time,aligned_eq,vector_time,entries,register_length]
  have : v.indices.length = v.len := rfl
  rw [this]
  have := enumerate_time v γ;linarith

def decode {n : ℕ} (a : Fin n → V × ℕ) (w : V ⊕ Fin n) :=
  Pulse.view w (fun i => Pulse.join i 0) (fun j => Pulse.read a j)

def make (v : Axis V) (γ : ℕ) := do
  let a ← addresses v γ
  let m ← tab v fun i => ref (inl i : Space v γ)
  let g ← tab (axis v γ) fun w => do
    let p ← decode a w
    Pulse.fst p
  let t ← tab (axis v γ) fun w => do
    let p ← decode a w
    Pulse.snd p
  let _ ← ref g
  let _ ← ref m
  ref (Grid.mk m g t)

theorem make_val (v : Axis V) (γ : ℕ) : (make v γ).val = grid v γ := by
  simp only [make,bind_val,ref_val,tab_val,addresses_val,grid]
  congr 1 <;> funext w <;> cases w <;> rfl

theorem make_time (v : Axis V) (γ : ℕ) :
    (make v γ).time ≤ 100*(v.len+1)*(v.len.log2+2)*(γ+1) := by
  let a := (addresses v γ).val
  let d := axis v γ
  have b := tab_le v (p:=fun i => ref (inl i : Space v γ)) (n:=1) (fun _ => le_rfl)
  have j := tab_le d (p:=fun w => decode a w >>= Pulse.fst) (n:=10)
    (fun w => by cases w <;> simp only [bind_time,decode,Pulse.view,Sum.elim_inl,Sum.elim_inr,Pulse.read,Pulse.join,Pulse.fst,Pulse.snd] <;> decide)
  have k := tab_le d (p:=fun w => decode a w >>= Pulse.snd) (n:=10)
    (fun w => by cases w <;> simp only [bind_time,decode,Pulse.view,Sum.elim_inl,Sum.elim_inr,Pulse.read,Pulse.join,Pulse.fst,Pulse.snd] <;> decide)
  have := addresses_time v γ
  dsimp only [a,d] at j k
  rw [axis_length] at j k
  simp only [make,bind_time,ref_time]
  nlinarith only [this,b,j,k,Nat.zero_le v.len,Nat.zero_le γ,Nat.zero_le v.len.log2,
    Nat.zero_le (v.len*γ),Nat.zero_le (v.len*v.len.log2),Nat.zero_le (v.len*γ*v.len.log2),
    Nat.zero_le (v.len.log2*γ)]

end
end FastLDMI.Global.Depot
