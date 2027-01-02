import NR53.TwinCost

/-! Addressable classes of identical rows. Canonical representatives are first occurrences in a supplied order. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

open UMP.Shell.TreeTransfer.Twins

open Beta TreeBasis

structure Partition where
  P : Type
  addr : P → ℕ
  inj : Function.Injective addr
  key : P → ℕ
  map : Mem ℕ
  read : ∀ i, map (addr i) = key i
  ps : List P
  full : ∀ i, i ∈ ps
  nd : ps.Nodup

namespace Partition
variable (p : Partition)
abbrev Q := ↥(Set.range p.key)
def label (i : p.P) : p.Q := ⟨p.key i,i,rfl⟩
def lookup (l : List p.P) (x : ℕ) := l.find? (fun i => decide (p.key i = x))
def atKey (x : ℕ) := p.lookup p.ps x
theorem has (q : p.Q) : (p.atKey q.val).isSome := by
  obtain ⟨i,e⟩ := q.property
  exact List.find?_isSome.mpr ⟨i,p.full i,decide_eq_true e⟩

def rep (q : p.Q) := (p.atKey q.val).get (p.has q)
theorem found (q : p.Q) : p.atKey q.val = some (p.rep q) := (Option.some_get (p.has q)).symm
theorem eq (q : p.Q) : p.key (p.rep q) = q.val :=
  by
    have h := p.found q
    unfold atKey lookup at h
    have b := List.find?_some h
    exact of_decide_eq_true b

def groups : Groups p.P p.Q := ⟨p.rep,p.label,fun i => Subtype.ext (p.eq i)⟩
def reps := p.ps.filter (fun i => decide (p.addr (p.rep (p.label i)) = p.addr i))
def ids := p.reps.map p.label

theorem selected (i : p.P) : i ∈ p.reps ↔ p.rep (p.label i) = i := by
  simp [reps,p.full,p.inj.eq_iff]

theorem distinct : p.ids.Nodup := by
  apply (p.nd.filter _).map_on
  intro i a j b h
  rw [← (p.selected i).mp a,← (p.selected j).mp b,h]

theorem all (q : p.Q) : q ∈ p.ids := by
  have e : p.label (p.rep q) = q := p.groups.exactKey q
  exact List.mem_map.mpr ⟨_,(p.selected _).mpr (congrArg _ e),e⟩

theorem size : p.ids.length ≤ p.ps.length := by
  rw [ids,List.length_map]
  exact List.length_filter_le _ _

def raw := (p.map,Reel.image 0 p.addr p.ps)
def cost : ℝ := (p.ps.length:ℝ)+1
def index (l : List p.P) (x : ℕ) := option 0 p.addr (p.lookup l x)
def store := p.index p.ps

theorem used (q : p.Q) : p.store q.val = (true,p.addr (p.rep q)) := by
  change option 0 p.addr (p.atKey q.val) = _
  rw [p.found]
  rfl

theorem next (i : p.P) (l : List p.P) :
    p.index (i::l) = NR53.store (p.index l) (p.key i) (true,p.addr i) := by
  funext x
  by_cases e : p.key i = x
  · subst x;simp [index,lookup,option]
  · rw [store_other _ _ (Ne.symm e)];simp [index,lookup,e]

end Partition

end NR53.Transfer
