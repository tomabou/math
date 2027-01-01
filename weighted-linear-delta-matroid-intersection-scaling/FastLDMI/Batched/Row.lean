import FastLDMI.Batched.Block

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Batched
open Shear Pulse
noncomputable section
variable {V K W α β : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D : Finset V} {i : W} {j : V} {x y : Matrix W V K} {q : Matrix V W K}
  {l : List α} {a n d k t m b : ℕ} {v : Axis V} {w : Axis W}
  {g : Rack.Guide V} {T : MM.Seed} {L : List (Term V W K)} {r : List W}
open Redo
variable {R : Fin m → W} {Y : Fin k → Term V W K}
variable {M : MM.Mat K m g.len}

def readAdd (g : Rack.Guide V) (u : Fin g.len → K) (f : V → K) (j : V) := do
  let a ← read f j
  let b ← extend g u j
  fadd a b

def insertAt (g : Rack.Guide V) (R : Fin m → W) (M : MM.Mat K m g.len)
    (i : Fin m) (x : Matrix W V K) := do
  let h ← read R i
  let u ← read M i
  let f ← read x h
  let y ← Rack.store g (readAdd g u f)
  let z ← Pulse.put x h y
  ref (Matrix.of z)

theorem store_le (a : Rack.Lists g C) (u : Fin g.len → K) (f : V → K) :
    (Rack.store g (readAdd g u f)).time ≤ (C.card+1)*58 := by
  apply Rack.store_le (n:=26) a
  intro j
  simp only [readAdd,bind_time,Pulse.read,fadd]
  have := extend_le g u j
  omega

theorem insert_le (a : Rack.Lists g C) (R : Fin m → W) (M : MM.Mat K m g.len)
    (u : Fin m) (x : Matrix W V K) :
    (insertAt g R M u x).time ≤ 20+(C.card+1)*58 := by
  simp only [insertAt,bind_time,Pulse.read,Pulse.put,ref_time]
  have := store_le a (M u) (x (R u))
  omega

def ProductAt (g : Rack.Guide V) (R : Fin m → W) (M : MM.Mat K m g.len)
    (L : List (Term V W K)) := ∀ i j, M i j = effects L (R i) (g.keys j)

theorem insert_val (a : Rack.Lists g C) (e : ProductAt g R M L)
    (u : Fin m) (x : Matrix W V K) (i : W) (k : j ∈ C) :
    (insertAt g R M u x).val i j =
      x i j + if i = R u then effects L i j else 0 := by
  simp only [insertAt,bind_val,Pulse.read,ref_val,Matrix.of_apply,Pulse.put]
  by_cases h : i = R u
  · subst i
    obtain ⟨t,p,d⟩ := a.good j k
    rw [Function.update_self,Rack.store_val a,if_pos k,if_pos rfl]
    simp only [readAdd,bind_val,Pulse.read,fadd,extend_get _ _ p,e u t,d]
  rw [Function.update_of_ne h,if_neg h,add_zero]


end
end FastLDMI.Batched
