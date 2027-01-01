import FastLDMI.Leap.Cap
import FastLDMI.Pulse.Scalar

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap.Code
open Arbor Polar Motion Isle Stability Rise Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open Grove.Code

def record (x : Store V K) (f : V → K) (l : List (Entry V K)) := do
  let y ← ref x
  let g ← ref f
  let w ← ref l
  ref (Report.mk y g w)

def prepend (u : ℤ) (r : Result V K) (w : Report V K) := do
  let n ← ref u
  let b ← ref r
  let e ← ref (Entry.mk n b)
  let l ← Pulse.cons e w.log
  record w.store w.beam l

def terminate (u : ℤ) (r : Result V K) := do
  let w ← record r.store r.signal []
  prepend u r w

theorem prepend_val (r : Result V K) (w : Report V K) :
    (prepend 1 r w).val = enter r w := rfl

theorem prepend_time (r : Result V K) (w : Report V K) : (prepend 1 r w).time = 19 := rfl

theorem terminate_val (u : ℤ) (r : Result V K) :
    (terminate u r).val = after u r := rfl

theorem terminate_time (u : ℤ) (r : Result V K) : (terminate u r).time = 27 := rfl

def go (v : Axis V) (C : Finset V) (h : V) (m : V → V) :
    ℕ → Store V K → ℤ → (V → K) → Pulse (Report V K)
  | 0, x, _, f => do
    let _ ← ref true
    record x f []
  | k+1,x,p,f => do
    let _ ← ref false
    let b ← can v C x p f h
    test b (fun _ => do
      let u ← scalar .ofNat (k+1)
      let r ← jump v C x h f u
      terminate u r) (fun _ => do
      let _ ← minus (k+1) 1
      let r ← Grove.Code.run v C h m x p f
      let t ← intAdd p 1
      let w ← go v C h m k r.store t r.signal
      prepend 1 r w)

theorem go_zero (v : Axis V) (C : Finset V) (h : V) (m : V → V) (x : Store V K)
    (p : ℤ) (f : V → K) :
    (go v C h m 0 x p f).val = stop x f ∧ (go v C h m 0 x p f).time = 9 := by
  rw [go]; exact ⟨rfl,rfl⟩

theorem go_hit (v : Axis V) (m : V → V) (k : ℕ) (z : Scene P C x L)
    (g : h ∈ C) (r : Ready C x p f h) :
    let w := go v C h m (k+1) x p f
    w.val = after (↑(k+1:ℕ)) (Code.outcome C x h f (↑(k+1:ℕ))) ∧
      w.time ≤ 2600*(v.len+1) := by
  have e := (can_val v x p f g).mpr r
  simp only [go,bind_val,ref_val,bind_time,test_val,test_time,e,if_true,ref_time,
    terminate_val,terminate_time,jump_val z r.1,true_and]
  constructor
  · rfl
  have := jump_le v C x h f (scalar .ofNat (k+1)).val
  have := can_le v C x p f h
  have a : (scalar .ofNat (k+1)).time = 3 := rfl
  omega

theorem go_miss (v : Axis V) (m : V → V) (k : ℕ) (g : h ∈ C) (r : ¬Ready C x p f h) :
    let t := Grove.Code.run v C h m x p f
    let y := go v C h m k t.val.store (p+1) t.val.signal
    let w := go v C h m (k+1) x p f
    w.val = enter t.val y.val ∧ w.time ≤ 100*(v.len+1) + t.time + y.time := by
  have e := mt (can_val v x p f g).mp r
  simp only [go,bind_val,ref_val,bind_time,test_val,test_time,if_neg e,ref_time,
    intAdd,minus,prepend_val,prepend_time,true_and]
  have := can_le v C x p f h
  omega


end
end FastLDMI.Leap.Code
