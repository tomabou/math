import FastLDMI.Tier.Repack
import FastLDMI.Tier.Guard
import FastLDMI.Pulse.Matrix
import FastLDMI.Maintain.Unit

/-!
# The boundary of a partial opening

The caller supplies a stripe whose roots are the components just
reached, the directory of each lower layer, the selected new hub
and the returned matrix of self contacts. Components which will be
opened completely have no destination in this pass.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Batch
open Polar Bundle Arbor Polar.Frontier Pulse
noncomputable section

variable {V K : Type} [Field K] [DecidableEq V] {h i j : V}


structure Deck (V K : Type) where
  group : V → V
  roots : Finset V
  nodes : V → Twig V K
  bins : V → Bin V K
  q : V → ℤ
  next : V → V
  H : Matrix V V K

def Deck.part (x : Deck V K) (h i : V) := x.group i = h

/-- A reference to the arrays read from the directory. The optional
row is the pending top retouch. The preceding version is shared. -/
structure Frame (V K : Type) where
  disk : Disk V K
  row : Option (V → K)
  under : Bin V K
  length : ℤ

def Frame.collect (v : Frame V K) (h : V) : Disk V K :=
  match v.row with
  | some f => v.disk.commit h f
  | none => v.disk

abbrev Draft (V K : Type) := V → Option (Frame V K)

structure Shared (V K : Type) where
  base : V → ℤ
  linear : Matrix V V K
  skew : Matrix V V K
  history : Finset V

def Shared.repack (z : Shared V K) (d : Disk V K) : Disk V K :=
  {d with base := z.base, linear := z.linear, skew := z.skew, history := z.history}

/-- A directory read checks the constructor before indexing its
corresponding pointer. The empty directory returns the constant answer
without allocating a table. -/
def markAt (L : Bin V K) (i : V) : Pulse (Option V) := do
  let z ← ref L
  let m ← ref z.owner
  read m i

def diskAt (L : Bin V K) (i : V) : Pulse (Option (Disk V K)) := do
  let z ← ref L
  let m ← ref z.read
  read m i

def prior (L : Bin V K) (i : V) : Pulse (Bin V K) := do
  let z ← ref L
  let m ← ref z.under
  read m i

def putSome {A : Type} (x : A) : Pulse (Option A) := do
  let v ← ref x
  ref (some v)

def isPinned (d : Axis V) (g : V → V) (h : V) (L : Bin V K) (i : V) : Pulse Bool := do
  let u ← read g i
  let b ← equal d u h
  test b (fun _ => do
    let k ← markAt L i
    Pulse.cases k (fun _ => ref false) (fun j => equal d j h)) (fun _ => ref true)

def both (a b : Bool) : Pulse Bool := test a (fun _ => ref b) (fun _ => ref false)

def detect (d : Axis V) (g : V → V) (h : V) (L : Bin V K) : Pulse Bool :=
  roll d.indices (isPinned d g h L) true both

section
omit [Field K]
theorem isPinned_correct (d : Axis V) (g : V → V) (h : V) (L : Bin V K) (i : V) :
    (isPinned d g h L i).val ↔ (g i = h → L.owner i = some h) := by
  simp only [isPinned,bind_val,Pulse.read,equal,test_val,decide_eq_true_eq,markAt,ref_val]
  by_cases y : g i = h
  · cases k : L.owner i <;> simp [Pulse.cases,y]
  simp [y]

theorem isPinned_time (d : Axis V) (g : V → V) (h : V) (L : Bin V K) (i : V) :
    (isPinned d g h L i).time ≤ 28 := by
  simp only [isPinned,bind_time,bind_val,Pulse.read,equal,test_time,markAt,ref_val,ref_time]
  cases L.owner i <;> simp [Pulse.cases,ref] <;> split <;> decide

theorem detect_correct (d : Axis V) (g : V → V) (h : V) (L : Bin V K) :
    (detect d g h L).val ↔ Pinned L (fun i => g i = h) h := by
  rw [detect,roll_val]
  suffices ∀ l : List V,
      l.foldr (fun i b => (both (isPinned d g h L i).val b).val) true = true ↔
        ∀ i ∈ l, g i = h → L.owner i = some h by
    simpa [Pinned,d.contains] using this d.indices
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    have k (a b : Bool) : (both a b).val ↔ a ∧ b := by cases a <;> cases b <;> simp [both,test]
    rw [List.foldr_cons,k,isPinned_correct,ih]
    simp

theorem detect_time (d : Axis V) (g : V → V) (h : V) (L : Bin V K) :
    (detect d g h L).time ≤ 3+d.len*37 := by
  refine roll_le (n:=28) (m:=3) _ _ _ (isPinned_time d g h L) ?_
  intro a b
  cases a <;> exact le_rfl
end

end
end FastLDMI.Tier.Batch
