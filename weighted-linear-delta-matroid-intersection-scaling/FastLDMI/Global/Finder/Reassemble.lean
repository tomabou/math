import FastLDMI.Global.Finder.Coordinates

/-! # Reassembling masks and the new pivot label after a local solution -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}

namespace Shelf
variable {s : Shelf h K} {i : G} {x y : V} {d e : Finset V}
    {p q : ∀ i, s.Label i}


def mask (s : Shelf h K) (d : Finset V) := paste g (s.flags.supports (s.read d))

theorem mask_at (s : Shelf h K) (d : Finset V) :
    parts g (s.mask d) = s.flags.supports (s.read d) := Arms.restore ..

theorem mask_empty (w : s.slots.Allowed d) (z : s.mask d = ∅) : d = ∅ := by
  have m : s.read d = fun i => (s.valid i).blank := by
    funext i
    have h := congrFun (s.mask_at d) i
    rw [z] at h
    exact Subtype.ext (((s.valid i).empty _ (s.read d i).property).mp (by
      change s.flags.supports (s.read d) i = ∅
      rw [← h]
      ext; simp [Arms.parts]))
  rw [← read_ok w,m,selected_blank]

def combine (s : Shelf h K) (k : V) (u : Record V K) : Record V K where
  indices := insert k u.indices
  height i := if i = k then 0 else u.height i
  vector := extendRows k s.rows u
  pick i := if i = k then ∅ else s.mask (u.pick i)

variable {u : Record V K}
    (o : s.Preparatory k B f) (v : u.Correct k s.slots (gram s.rows B) (s.rows *ᵥ f))

theorem away {i : V} (e : i ∈ u.indices) (v : u.Correct k s.slots (gram s.rows B) (s.rows *ᵥ f)) :
    i ≠ k := fun z => v.spare (z ▸ e)

include o v in
theorem board : Board k (s.combine k u) := by
  refine ⟨mem_insert_self ..,?_,?_,extend_good s.free o.unit v,?_,?_,?_⟩
  · intro i t
    by_cases a : i = k
    · simp [combine,a]
    have p := v.pos i ((mem_insert.mp t).resolve_left a)
    simp [combine,a,p.ne']
  · intro i t j y
    by_cases a : i = k
    · simp [combine,a] at y
    by_cases b : j = 0
    · exact ⟨k,mem_insert_self ..,by simp [combine,b]⟩
    obtain ⟨w,m,z⟩ := v.packed _ ((mem_insert.mp t).resolve_left a) j
      (Nat.pos_of_ne_zero b) (by simpa [combine,a] using y)
    exact ⟨w,mem_insert_of_mem m,by simpa [combine,away m v] using z⟩
  · intro i _ a
    simp [combine,extendRows,a,liftArm]
  · exact (extendRows_row ..).trans (if_pos rfl)
  intro i t
  by_cases a : i = k
  · simp [combine,a]
  have m := (mem_insert.mp t).resolve_left a
  exact ⟨fun z => (v.used i m (mask_empty (v.legal i m) (by simpa [combine,a] using z))).elim,
    fun z => (a z).elim⟩

def source (s : Shelf h K) (k : V) (u : Record V K)
    (j : ↥(s.combine k u).indices) : ∀ i, s.Label i :=
  if j.val = k then fun i => (s.valid i).blank else s.read (u.pick j.val)

theorem source_support (w : Board k (s.combine k u)) (j : ↥(s.combine k u).indices) :
    parts g (w.flag.support j) = s.flags.supports (s.source k u j) := by
  change parts g (if j.val = k then ∅ else s.mask (u.pick j.val)) = _
  rw [source]
  split
  · funext i
    change parts g ∅ i = (s.valid i).flag.support _
    rw [(s.valid i).blank_eq]
    ext; simp [Arms.parts]
  exact s.mask_at _

end Shelf

end
end FastLDMI.Global.Finder
