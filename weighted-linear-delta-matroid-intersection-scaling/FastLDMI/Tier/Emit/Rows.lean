import FastLDMI.Tier.Emit.Contacts

/-!
# Emitting the selected rows only

The physical-to-auxiliary split is implemented by one index comparison.
A column outside the physical block receives zero correction.
-/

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


def physical (j : Fin (m+n)) : Pulse (Option (Fin m)) :=
  verified (lt j.val m) (P := fun b => b = true ↔ j.val < m)
    (by simp [Pulse.lt]) fun b a => do
      let _ ← ref j
      if w : b then ref (some ⟨j.val,a.mp w⟩) else ref none

theorem physical_val (j : Fin (m+n)) :
    (physical j).val = if w : j.val < m then some ⟨j.val,w⟩ else none := by
  by_cases t : j.val < m <;> simp [physical,verified_val,Pulse.lt,t]

theorem physical_time (j : Fin (m+n)) : (physical j).time ≤ 8 := by
  simp only [physical,verified_time,bind_time,ref_time,Pulse.lt]
  split <;> simp only [ref_time] <;> decide

def correction (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V)
    (v : Frame V K) (i j : Fin m) : Pulse K := do
  let a ← domainAt r x e h i
  let b ← domainAt r x e h j
  let c ← Batch.both a b
  test c (fun _ => do
    let p ← ref v.disk
    let L ← ref p.linear
    let t ← ref e.symm
    let s ← read t i
    let z ← read t j
    let v ← Pulse.cell L s z
    let a ← identityCell K (ordinal m) i j
    fsub v a) (fun _ => ref 0)

def mixed (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V)
    (v : Frame V K) (g : Fin k → Fin m) (i : Fin k) (j : Fin (m+n)) : Pulse K := do
  let a ← read g i
  let t ← physical j
  Pulse.cases t (fun _ => ref 0) (correction r x e h v a)

def cast (n : ℕ) (g : Fin k → Fin m) (i : Fin k) : Pulse (Fin (m+n)) := do
  let a ← read g i
  ref (Fin.castAdd n a)

def emitLinear (n : ℕ) (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V)
    (v : Frame V K) (g : Fin k → Fin m) : Pulse (Instruction K (m+n)) := do
  let a ← tab (ordinal k) (cast n g)
  let L ← Pulse.fill (ordinal k) (ordinal (m+n)) (mixed r x e h v g)
  let a' ← ref a
  let L' ← ref L
  let _ ← ref k
  ref (.many k a' L')

theorem correction_val (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V)
    (v : Frame V K) (i j : Fin m) :
    (correction r x e h v i j).val = mixing (enlarged x e h (v.collect h)).linear i j := by
  have c : (v.collect h).linear = v.disk.linear := by unfold Frame.collect; split <;> rfl
  have b (a t : Bool) : (Batch.both a t).val ↔ a ∧ t := by cases a <;> cases t <;> simp [Batch.both,test]
  simp only [correction,bind_val,test_val,b,ref_val,Pulse.read,cell_val,identityCell_val,fsub,
    mixing,enlarged,of_apply,c]
  change (if domain x e h i ∧ domain x e h j then _ else _) = _
  split <;> simp [Matrix.one_apply]

theorem correction_time (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V)
    (v : Frame V K) (i j : Fin m) :
    (correction r x e h v i j).time ≤ 80 := by
  have b (a t : Bool) : (Batch.both a t).time = 3 := by cases a <;> rfl
  have := domainAt_time r x e h i
  have := domainAt_time r x e h j
  have := identityCell_time K (ordinal m) i j
  simp only [correction,bind_time,b,ref_time,test_time,Pulse.read,cell_time,fsub]
  split <;> omega

theorem mixed_val (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V)
    (v : Frame V K) (g : Fin k → Fin m) (i : Fin k) (j : Fin (m+n)) :
    (mixed r x e h v g i j).val =
      Material.Pending.rows n g (enlarged x e h (v.collect h)).linear i j := by
  simp only [mixed,bind_val,Pulse.read,physical_val,Material.Pending.rows,of_apply]
  split <;> simp [Pulse.cases,correction_val]

theorem mixed_time (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V)
    (v : Frame V K) (g : Fin k → Fin m) (i : Fin k) (j : Fin (m+n)) :
    (mixed r x e h v g i j).time ≤ 104 := by
  have := physical_time j
  simp only [mixed,bind_time,Pulse.read]
  cases (physical j).val with
  | none => simp [Pulse.cases]; omega
  | some a =>
    have := correction_time r x e h v (g i) a
    simp only [Pulse.cases]
    omega

theorem emitLinear_val (n : ℕ) (r : Axis V) (x : Deck V K) (e : V ≃ Fin m)
    (h : V) (v : Frame V K) (g : Fin k → Fin m) :
    (emitLinear n r x e h v g).val =
      Material.Pending.linear n g (enlarged x e h (v.collect h)).linear := by
  simp only [emitLinear,bind_val,ref_val,tab_val,fill_val,mixed_val,cast,Pulse.read]
  rfl

theorem emitLinear_time (n : ℕ) (r : Axis V) (x : Deck V K) (e : V ≃ Fin m)
    (h : V) (v : Frame V K) (g : Fin k → Fin m) :
    (emitLinear n r x e h v g).time ≤ 160*((m+n+1)*k+1) := by
  have a := tab_le (ordinal k) (p:=cast n g) (n:=5) (fun _ => le_rfl)
  have b := fill_time (ordinal k) (ordinal (m+n)) (mixed_time r x e h v g)
  simp only [ordinal_len] at a b
  simp only [emitLinear,bind_time,ref_time]
  nlinarith
end
end FastLDMI.Tier.Emit
