import FastLDMI.Tier.Emit.Mask

/-!
# Emitting the alternating block

Each pair of local coordinates is visited exactly once. A scalar access
to the stored skew part also picks up the last fan correction.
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


def emitEntry (n : ℕ) (r : Axis V) (e : V ≃ Fin m) (h : V) (v : Frame V K)
    (f : Fin p → Fin m) (i j : Fin p) : Pulse (Instruction K (m+n)) := do
  let a ← read f i
  let b ← read f j
  let t ← ref e.symm
  let u ← read t a
  let w ← read t b
  let c ← deferred r v h u w
  let k ← lt a.val b.val
  let y ← test k (fun _ => fneg c) (fun _ => ref 0)
  let d ← ref (Fin.castAdd n a)
  let z ← ref (Fin.castAdd n b)
  let q ← ref (Ink.mk d z y)
  ref (Instruction.add q)

def emitRow (r : Axis V) (e : V ≃ Fin m) (h : V) (v : Frame V K)
    (f : Fin p → Fin m) (i : Fin p) (xs : Program K (m+n)) : Pulse (Program K (m+n)) :=
  roll (List.finRange p) (emitEntry n r e h v f i) xs Pulse.cons

def emitBlock (r : Axis V) (e : V ≃ Fin m) (h : V) (v : Frame V K)
    (f : Fin p → Fin m) (xs : Program K (m+n)) : Pulse (Program K (m+n)) :=
  roll (List.finRange p) (fun i => ref i) xs (emitRow r e h v f)

theorem emitEntry_time (n : ℕ) (r : Axis V) (e : V ≃ Fin m) (h : V) (v : Frame V K)
    (f : Fin p → Fin m) (i j : Fin p) :
    (emitEntry n r e h v f i j).time ≤ 128 := by
  have := deferred_time r v h (e.symm (f i)) (e.symm (f j))
  simp only [emitEntry,bind_time,Pulse.read,ref_time,ref_val,test_time,lt,fneg]
  split <;> omega

theorem emitEntry_val (n : ℕ) (r : Axis V) (v : Frame V K)
    (a : Chosen (domain x e h) f) (i j : Fin p) :
    (emitEntry n r e h v f i j).val = Instruction.add (Material.Pending.cell n
      (enlarged x e h (v.collect h)).skew (f i) (f j)) := by
  have u : ∀ i, domain x e h (f i) := (span_domain a).mem
  simp only [emitEntry,bind_val,Pulse.read,ref_val,test_val,lt,decide_eq_true_eq,
    deferred_val,fneg,Material.Pending.cell,enlarged,of_apply,u,and_self,if_true]
  rfl

theorem emitRow_time (r : Axis V) (e : V ≃ Fin m) (h : V) (v : Frame V K)
    (f : Fin p → Fin m) (i : Fin p) (xs : Program K (m+n)) :
    (emitRow r e h v f i xs).time ≤ 3+p*139 := by
  simpa only [List.length_finRange] using
    roll_le (List.finRange p) xs Pulse.cons (emitEntry_time n r e h v f i) (m:=5)
      (fun _ _ => le_rfl)

theorem emitBlock_time (r : Axis V) (e : V ≃ Fin m) (h : V) (v : Frame V K)
    (f : Fin p → Fin m) (xs : Program K (m+n)) :
    (emitBlock r e h v f xs).time ≤ 160*(p^2+1) := by
  unfold emitBlock
  refine (roll_le _ _ _ (n:=1) (fun _ => le_rfl) (emitRow_time r e h v f)).trans ?_
  rw [List.length_finRange]
  nlinarith

theorem emitRow_val (r : Axis V) (v : Frame V K) (a : Chosen (domain x e h) f)
    (i : Fin p) (xs : Program K (m+n)) :
    (emitRow r e h v f i xs).val =
      ((List.finRange p).map fun j => Instruction.add
        (Material.Pending.cell n (enlarged x e h (v.collect h)).skew (f i) (f j))) ++ xs := by
  rw [emitRow,roll_val]
  simp only [emitEntry_val n r v a,Pulse.cons]
  generalize List.finRange p = l
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.foldr_cons,List.map_cons,List.cons_append,ih]

theorem emitBlock_val (r : Axis V) (v : Frame V K) (a : Chosen (domain x e h) f)
    (xs : Program K (m+n)) :
    (emitBlock r e h v f xs).val =
      Material.Pending.contacts n f (enlarged x e h (v.collect h)).skew ++ xs := by
  rw [emitBlock,roll_val,Material.Pending.contacts,Material.Pending.block]
  simp only [ref_val,emitRow_val r v a]
  suffices ∀ l : List (Fin p),
      l.foldr (fun i z => ((List.finRange p).map fun j => Instruction.add
        (Material.Pending.cell n (enlarged x e h (v.collect h)).skew (f i) (f j))) ++ z) xs =
      (l.flatMap fun i => (List.finRange p).map fun j =>
        Material.Pending.cell n (enlarged x e h (v.collect h)).skew (f i) (f j)).map
          Instruction.add ++ xs from this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons,List.flatMap_cons,List.map_append,List.append_assoc,List.map_map,ih]
    rfl
end
end FastLDMI.Tier.Emit
