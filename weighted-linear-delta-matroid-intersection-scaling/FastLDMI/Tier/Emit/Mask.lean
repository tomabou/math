import FastLDMI.Tier.Emit.Extend

/-! # Producing the two compact index sets for one active component -/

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

open Pulse

def ordinal (m : ℕ) : Axis (Fin m) := .fin m ⟨0,0,0,0⟩

@[simp] theorem ordinal_len (m : ℕ) : (ordinal m).len = m := by
  rw [Axis.length_eq,Fintype.card_fin]

theorem compact_bound (b : Flags m) :
    (compact b).cost ≤ 32 * (m+1 + ((compact b).value.size)^2) := by
  have e := (gather_spec b (List.finRange m)).2
  rw [List.length_finRange] at e
  have c := (freeze_spec (MM.Schur.gather b (List.finRange m)).value).2
  simp only [compact,e,(freeze_spec _).1]
  unfold loopCost at c
  nlinarith

omit [Field K] in
theorem size_order (a : Chosen (domain x e h) f)
    (b : Chosen (exceptional x e h d) g) : k ≤ p := by
  rw [a.card,b.card]
  apply card_le_card
  intro i s
  rw [mem_mask,exception_eq] at s
  exact mem_mask.mpr ((domain_eq ..).mpr s.1)

def domainAt (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V) (i : Fin m) : Pulse Bool := do
  let t ← ref e.symm
  let b ← read t i
  let g ← ref x.group
  let z ← read g b
  equal r z h

def specialAt (a : Flags m) (e : V ≃ Fin m) (v : Frame V K) (i : Fin m) : Pulse Bool := do
  let b ← read a i
  test b (fun _ => do
    let t ← ref e.symm
    let j ← read t i
    let z ← ref v.disk
    let p ← ref z.history
    bit p j) (fun _ => ref false)

def scan (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V) (v : Frame V K) :
    Pulse (Selection m × Selection m) := do
  let a ← tab (ordinal m) (domainAt r x e h)
  let b ← tab (ordinal m) (specialAt a e v)
  let c ← invoke (compact a)
  let d ← invoke (compact b)
  join c d

abbrev component (x : Deck V K) (e : V ≃ Fin m) (h : V) :=
  (compact (domain x e h)).value

abbrev history (x : Deck V K) (e : V ≃ Fin m) (h : V) (v : Frame V K) :=
  (compact (exceptional x e h (v.collect h))).value

section
omit [Field K]

theorem domainAt_time (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V) (i : Fin m) :
    (domainAt r x e h i).time ≤ 16 := by simp [domainAt,Pulse.read,equal]

theorem specialAt_time (a : Flags m) (e : V ≃ Fin m) (v : Frame V K) (i : Fin m) :
    (specialAt a e v i).time ≤ 24 := by
  simp only [specialAt,bind_time,test_time,ref_time,Pulse.read,bit]
  split <;> decide

theorem domainAt_val (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V) :
    (tab (ordinal m) (domainAt r x e h)).val = domain x e h := rfl

end
theorem specialAt_val (x : Deck V K) (e : V ≃ Fin m) (h : V) (v : Frame V K) :
    (tab (ordinal m) (specialAt (domain x e h) e v)).val = exceptional x e h (v.collect h) := by
  have k : (v.collect h).history = v.disk.history := by
    unfold Frame.collect; split <;> rfl
  funext i
  simp only [tab_val,specialAt,bind_val,test_val,ref_val,Pulse.read,bit,exceptional,k]
  cases domain x e h i <;> rfl

theorem scan_val (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V) (v : Frame V K) :
    (scan r x e h v).val = (component x e h,history x e h v) := by
  simp only [scan,bind_val,domainAt_val,specialAt_val,invoke_val,Pulse.join]

theorem scan_time (r : Axis V) (x : Deck V K) (e : V ≃ Fin m) (h : V) (v : Frame V K) :
    (scan r x e h v).time ≤ 128*(m+1+(component x e h).size^2) := by
  have a := tab_le (ordinal m) (domainAt_time r x e h)
  have b := tab_le (ordinal m) (specialAt_time (domain x e h) e v)
  rw [ordinal_len] at a b
  have t := compact_bound (domain x e h)
  have w := compact_bound (exceptional x e h (v.collect h))
  have y := size_order (compact_chosen (domain x e h))
    (compact_chosen (exceptional x e h (v.collect h)))
  have := Nat.pow_le_pow_left y 2
  simp only [scan,bind_time,domainAt_val,specialAt_val,invoke_time,Pulse.join,component]
  omega
end
end FastLDMI.Tier.Emit
