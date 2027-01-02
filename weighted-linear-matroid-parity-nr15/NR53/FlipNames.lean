import NR53.PivotBridge
import NR53.Scatter
import NR53.FlipPlan
import NR53.FlipLimit
import NR53.FlipOrigin

/-! Bookkeeping for a physical pivot. Both legs of a pair are addressed by its original number. Retained singles reuse their recorded positions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
abbrev Addr := Mem ℕ × Mem ℕ × Mem ℕ
abbrev Switch := (ℕ × ℕ × ℕ) × Addr × Answer × Answer
variable {v : Addr} {l u : Answer} {o : Switch}

structure Names (a : Layout p S n) (v : Addr) : Prop where
  tip : ∀ i : Fin p, v.1 i.val = (a.leg (i,false)).val
  other : ∀ i : Fin p, v.2.1 (v.1 i.val) = (a.leg (i,true)).val
  one : ∀ j : ↥S, v.2.2 j.val.val = (a.unit j).val

theorem Names.restrict (q : Names a v) (t : T ⊆ S) : Names (a.restrict t) v :=
  ⟨q.tip,q.other,fun j => q.one ⟨j.val,t j.property⟩⟩

structure Masks (l : Answer) (J : Selection p) (S : Selection r) : Prop where
  pair : ∀ i : Fin p, l.1 i.val = true ↔ i ∈ J
  one : ∀ j : Fin r, l.2 j.val = true ↔ j ∈ S

def diff (p : ℕ) (l u : Answer) :=
  tab false p (fun i => l.1 i ^^ u.1 i)

def lost (r : ℕ) (l u : Answer) :=
  tab false r (fun j => l.2 j && !u.2 j)

theorem Masks.pairs (b : Masks l J S) (c : Masks u K T) (i : Fin p) :
    diff p l u i.val = true ↔ i ∈ J ∆ K := by
  rw [diff,tab_in _ _ i.isLt,mem_symmDiff,← b.pair,← c.pair]
  cases l.1 i.val <;> cases u.1 i.val <;> decide

theorem Masks.singles (b : Masks l J S) (c : Masks u K T) (i : Fin r) :
    lost r l u i.val = true ↔ i ∈ S ∧ i ∉ T := by
  rw [lost,tab_in _ _ i.isLt,← b.one,← c.one]
  cases l.2 i.val <;> cases u.2 i.val <;> decide

def addr2 (p : ℕ) (v : Addr) :=
  tab 0 p (fun i => v.2.1 (v.1 i))

def united (n : ℕ) (a b c : Mem Bool) :=
  tab false n (fun i => a i || b i || c i)

def bits (o : Switch) :=
  let p := o.1.1
  let r := o.1.2.1
  let v := o.2.1
  let l := o.2.2.1
  let u := o.2.2.2
  let g := diff p l u
  united o.1.2.2 (scatter v.1 g p) (scatter (addr2 p v) g p)
    (scatter v.2.2 (lost r l u) r)

end NR53.Branched
