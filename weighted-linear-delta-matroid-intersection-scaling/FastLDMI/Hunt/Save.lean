import FastLDMI.Hunt.Lookup

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

/-- A fixed-size record constructor. Array fields are references. -/
def pack (tag : V → V) (kind : V → Kind) (stamp : V → ℕ) (side : V → V)
    (coeff : V → K) (seen : V → Bool) (first : V → Option V) (last : ℕ) := do
  let a ← ref tag
  let b ← ref kind
  let c ← ref stamp
  let d ← ref side
  let e ← ref coeff
  let f ← ref seen
  let g ← ref first
  let h ← ref last
  ref (⟨a,b,c,d,e,f,g,h⟩ : State V K)

theorem pack_val (a : V → V) (b c d) (e : V → K) (f g h) :
    (pack a b c d e f g h).val = ⟨a,b,c,d,e,f,g,h⟩ := rfl
theorem pack_time (a : V → V) (b c d) (e : V → K) (f g h) :
    (pack a b c d e f g h).time = 17 := rfl

def fresh (o : V → V → Pulse K) (i b : V) (x : K) (j : V) := do
  let y ← cell o i j b x
  let z ← fzero y
  Pulse.neg z

def logFirst (o : V → V → Pulse K) (i b : V) (x : K) (r : V → Bool)
    (j : V) (a : Option V) := do
  let p ← read r j
  let z ← fresh o i b x j
  let n ← Pulse.neg z
  let c ← either p n
  test c (fun _ => ref a) (fun _ => ref (some i))

def logSeen (o : V → V → Pulse K) (i b : V) (x : K) (j : V) (a : Bool) := do
  let z ← fresh o i b x j
  either a z

/-- Read the required scalars first. Log before overwriting seen bits. -/
def save (o : V → V → Pulse K) (f : V → K) (t : State V K) (i : V) (l : List V) := do
  let x ← ratio o f t i
  let j ← read t.tag i
  let y ← plus t.last 1
  let a ← edit l t.first (logFirst o i j x t.seen)
  let r ← edit l t.seen (logSeen o i j x)
  let z ← put t.stamp i y
  let w ← put t.side i j
  let c ← put t.coeff i x
  pack t.tag t.kind z w c r a y

namespace Reads
variable (g : Reads D o)
include g
theorem fresh_val (i b : V) (x : K) (j : V) :
    (fresh o i b x j).val = decide ((D.B *ᵥ col i b x) j ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [fresh,bind_val,neg_val,fzero,g.cell_val,decide_eq_true_eq,ne_eq]

theorem fresh_le (i b : V) (x : K) (j : V) : (fresh o i b x j).time ≤ 528 := by
  simp only [fresh,bind_time,fzero,Pulse.neg,test_time,ref_time,ite_self]
  have := g.cell_le i j b x; omega

theorem logFirst_le (i b : V) (x : K) (r : V → Bool) (j : V) (a : Option V) :
    (logFirst o i b x r j a).time ≤ 548 := by
  simp only [logFirst,bind_time,Pulse.read,Pulse.neg,either,test_time,ref_time,ite_self]
  have := g.fresh_le i b x j; omega

theorem logSeen_le (i b : V) (x : K) (j : V) (a : Bool) :
    (logSeen o i b x j a).time ≤ 532 := by
  simp only [logSeen,bind_time,either,test_time,ref_time,ite_self]
  have := g.fresh_le i b x j; omega

theorem save_le (f : V → K) (t : State V K) (i : V) (l : List V) :
    (save o f t i l).time ≤ 1200*(l.length+1) := by
  unfold save
  refine (block (g.ratio_le _ _ _) fun x => block (le_refl 3) fun j =>
    block (le_refl 3) fun y => block (edit_le (g.logFirst_le _ _ _ _) _ _) fun a =>
    block (edit_le (g.logSeen_le _ _ _) _ _) fun r =>
    block (le_refl 4) fun z => block (le_refl 4) fun w =>
    block (le_refl 4) fun c => (pack_time ..).le).trans ?_
  omega

theorem save_val (t : State V K) (i : V) (d : l.Nodup) :
    (save o D.c t i l).val = Hunt.save D t i l := by
  have a (b : Bool) : (Pulse.neg b).val = !b := by cases b <;> rfl
  have e (b c : Bool) : (either b c).val = (b || c) := by cases b <;> rfl
  simp only [save,bind_val,g.ratio_val,Pulse.read,plus,put,pack_val,Hunt.save,State.commit]
  congr 1
  · funext j; by_cases z : j = i
    · subst j; simp
    · rw [Function.update_of_ne z,if_neg z]
  · funext j; by_cases z : j = i
    · subst j; simp
    · rw [Function.update_of_ne z,if_neg z]
  · funext j; by_cases z : j = i
    · subst j; simp
    · rw [Function.update_of_ne z,if_neg z]
  · funext j; simp only [edit_val d,logSeen,bind_val,g.fresh_val,e,State.trial]
  · funext j; simp only [edit_val d,logFirst,bind_val,Pulse.read,test_val,ref_val,g.fresh_val,a,e,
      State.trial]
end Reads


end
end FastLDMI.Hunt.Code
