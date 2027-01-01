import FastLDMI.TS2.Direct.Solution

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Direct

open Genuine
variable {V U G W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype G] [DecidableEq G] {g : V → G} {h : Heads g} {k : V}
    {T : Table V K} {R : Table.Tables g K} {d : Finset V} {r f : V → K}
    {s : Shelf h K} {u : Record V K} {l : ℤ} {B : Matrix V V K}
    {p : ∀ i, s.Label i} {C : Change V K} {a : Arms.Allowed g}
    {pass : (∀ i, Ports h K i) → Prop}

open Shelf
variable {u : Record V K}
    (o : s.Preparatory k B f) (v : Solution u k s.slots (gram s.rows B) (s.rows *ᵥ f))

theorem far {i : V} (e : i ∈ u.indices) (v : Solution u k s.slots (gram s.rows B) (s.rows *ᵥ f)) :
    i ≠ k := fun z => v.spare (z ▸ e)

include o v in
theorem board : Board k (s.combine k u) := by
  refine ⟨mem_insert_self ..,?_,?_,extend_good s.free o.unit v,?_,?_,?_⟩
  · intro i t
    by_cases a : i = k
    · simp [Shelf.combine,a]
    have p := v.pos i ((mem_insert.mp t).resolve_left a)
    simp [Shelf.combine,a,p.ne']
  · intro i t j y
    by_cases a : i = k
    · simp [Shelf.combine,a] at y
    by_cases b : j = 0
    · exact ⟨k,mem_insert_self ..,by simp [Shelf.combine,b]⟩
    obtain ⟨w,m,z⟩ := v.packed _ ((mem_insert.mp t).resolve_left a) j
      (Nat.pos_of_ne_zero b) (by simpa [Shelf.combine,a] using y)
    exact ⟨w,mem_insert_of_mem m,by simpa [Shelf.combine,far m v] using z⟩
  · intro i _ a
    simp [Shelf.combine,extendRows,a,liftArm]
  · exact (extendRows_row ..).trans (if_pos rfl)
  intro i t
  by_cases a : i = k
  · simp [Shelf.combine,a]
  have m := (mem_insert.mp t).resolve_left a
  exact ⟨fun z => (v.used i m (mask_empty (v.legal i m) (by simpa [Shelf.combine,a] using z))).elim,
    fun z => (a z).elim⟩



include o v
theorem answer (w : Board k (s.combine k u)) (j : ↥(s.combine k u).indices) (r : V → K) :
    armsTest h k (fuse k f B) r (s.flags.virtual (s.source k u j)) ↔
      (w.flag.arm j).reads r := by
  by_cases a : j.val = k
  · rw [s.rest o.alt o.unit (by rw [source,if_pos a,selected_blank]),blank_read w a]
  have t := new_at a
  have b : s.selected (s.source k u j) = u.pick j.val := by
    rw [source,if_neg a,read_ok (v.legal _ t)]
  rw [o.check (b.trans_ne (v.used _ t)),b,v.exact _ t,new_read w a]

end Direct

end
end FastLDMI.TS2
