import FastLDMI.Tier.Emit.Rows

/-! # Two turns, one sparse congruence and one local contact block -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Emit
open Polar Arbor Polar.Frontier Batch
noncomputable section
open MM MM.Schur
variable {V K : Type} [Field K] [DecidableEq V] {m n k p : ℕ}
  {x : Deck V K} {v : Frame V K} {h : V} {e : V ≃ Fin m}
  {f : Fin p → Fin m} {g : Fin k → Fin m} {a b i j : Fin m}
  {w u : Fin n} {P P₀ : Book V K} {M A N : Polar.Change V K} {l : ℤ}
variable {d : Disk V K} {Y : Bin V K}

open Pulse Material
variable {xs : Program K (m+n)}


def assemble (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V)
    (v : Frame V K) (f : Fin p → Fin m) (g : Fin k → Fin m)
    (w u : Fin n) (xs : Program K (m+n)) : Pulse (Program K (m+n)) := do
  let q ← ref e.toFun
  let z ← ref v.disk
  let j ← ref z.initial
  let a ← read q j
  let t ← invoke (Material.Pending.swapRun a u xs)
  let L ← emitLinear n r x e h v g
  let y ← Pulse.cons L t
  let c ← emitBlock r e h v f y
  let b ← read q h
  invoke (Material.Pending.swapRun b w c)

theorem assemble_val (r : Axis V) (v : Frame V K)
    (a : Chosen (domain x e h) f) (g : Fin k → Fin m)
    (w u : Fin n) (xs : Program K (m+n)) :
    (assemble r x e h v f g w u xs).val =
      Material.Pending.opening (enlarged x e h (v.collect h)) f g w u ++ xs := by
  have c : (v.collect h).initial = v.disk.initial := by unfold Frame.collect; split <;> rfl
  have l : (enlarged x e h (v.collect h)).initial = e v.disk.initial := congrArg e c
  have t : (enlarged x e h (v.collect h)).hub = e h := rfl
  simp only [assemble,bind_val,ref_val,Pulse.read,invoke_val,Pulse.cons,
    emitLinear_val,emitBlock_val r v a,(Material.Pending.swap_run ..).1,
    Material.Pending.opening,l,t,List.append_assoc,List.singleton_append]
  rfl

theorem assemble_time (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V)
    (v : Frame V K) (f : Fin p → Fin m) (g : Fin k → Fin m)
    (w u : Fin n) (xs : Program K (m+n)) :
    (assemble r x e h v f g w u xs).time ≤ 1024*((m+n+1)*(k+1)+p^2) := by
  have a := (Material.Pending.swap_run (e v.disk.initial) u xs).2
  have b := emitLinear_time n r x e h v g
  let ys := (emitLinear n r x e h v g).val ::
    (Material.Pending.swapRun (e v.disk.initial) u xs).value
  have t := emitBlock_time r e h v f ys
  have c := (Material.Pending.swap_run (e h) w (emitBlock r e h v f ys).val).2
  simp only [assemble,bind_time,ref_time,ref_val,Pulse.read,invoke_time,Pulse.cons,invoke_val]
  unfold ys at t c
  simp only [show e.toFun = ⇑e from rfl]
  rw [Nat.mul_add (m+n+1),Nat.mul_one]
  omega

def emit (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V) (v : Frame V K)
    (w u : Fin n) (xs : Program K (m+n)) : Pulse (Program K (m+n)) := do
  let s ← scan r x e h v
  let a ← fst s
  let b ← snd s
  let f ← ref a.index
  let g ← ref b.index
  assemble r x e h v f g w u xs

def sectionCode (x : Deck V K) (e : V ≃ Fin m) (h : V) (v : Frame V K)
    (w u : Fin n) : Program K (m+n) :=
  Material.Pending.opening (enlarged x e h (v.collect h))
    (component x e h).index (history x e h v).index w u

theorem emit_val (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V)
    (v : Frame V K) (w u : Fin n) (xs : Program K (m+n)) :
    (emit r x e h v w u xs).val = sectionCode x e h v w u ++ xs := by
  simp only [emit,bind_val,scan_val,Pulse.fst,Pulse.snd,ref_val]
  exact assemble_val r v (compact_chosen _) _ _ _ _

theorem emit_time (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V)
    (v : Frame V K) (w u : Fin n) (xs : Program K (m+n)) :
    (emit r x e h v w u xs).time ≤
      2048*((m+n+1)*((history x e h v).size+1)+(component x e h).size^2) := by
  have a := scan_time r x e h v
  have b := assemble_time r x e h v (component x e h).index (history x e h v).index w u xs
  have y : m+1 ≤ (m+n+1)*((history x e h v).size+1) :=
    (show m+1 ≤ m+n+1 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  simp only [emit,bind_time,scan_val,Pulse.fst,Pulse.snd,ref_val,ref_time]
  omega
end
end FastLDMI.Tier.Emit
