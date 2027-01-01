import FastLDMI.Global.Finder.Leading

/-! # Propagation of one ordered basis from the ordinary one-source solver -/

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

variable {u : Record V K}
    (o : s.Preparatory k B f) (v : u.Correct k s.slots (gram s.rows B) (s.rows *ᵥ f))
    {w : Board k (s.combine k u)}
    {z j : ↥(s.combine k u).indices}


include o v

theorem solve (w : Board k (s.combine k u)) :
    Solution Arms.Point.reads (armsTest h k (fuse k f B)) s.flags w.flag (s.source k u) := by
  constructor
  · intro r p x
    by_cases e : s.selected p = ∅
    · exact ⟨w.blank,(blank_read w (j := w.blank) rfl).mpr ((s.rest o.alt o.unit e).mp x)⟩
    obtain ⟨y,t,b⟩ := blank_higher v w (j := w.blank) rfl e ((o.check e _).mp x)
    exact ⟨y,b⟩
  · intro j r no
    by_cases m : j.val = k
    · have a : s.selected (s.source k u j) = ∅ := by
        rw [source,if_pos m,selected_blank]
      exact (s.rest o.alt o.unit a).trans (blank_read w m).symm
    have c := chosen v _ m
    have b := new_at m
    rw [o.check (c.trans_ne (v.used _ b)),c,v.leading _ b _ ((project_higher v w m).not.mp no),
      new_read w m]
  · intro j p up ne r x
    have a := rise up
    have diff : s.selected p ≠ s.selected (s.source k u j) :=
      fun g => ne (s.selected_inj g)
    have t : s.selected p ≠ ∅ := by
      intro y
      apply diff
      rw [y]
      symm
      exact eq_empty_iff_forall_notMem.mpr fun z m => by
        obtain ⟨_,k,_⟩ := a z m; rw [y] at k; contradiction
    have b := (o.check t r).mp x
    by_cases m : j.val = k
    · exact blank_higher v w m t b
    apply (project_higher v w m).mpr
    rw [chosen v _ m] at a diff
    exact v.strict _ (new_at m) _ (allowed _) a diff _ b
  exact w.separates

omit o v in
theorem propagate (t : Join g R h B k f l)
    (y : Firm k ((Table.node g R B k f).rise k l))
    (m : s.flags.Exact (tests h K) (offer h R a))
    {b : Matrix V V K} {p : V → K}
    (eb : b = tight (Table.join g R).q B) (ep : p = exactRow (Table.join g R).q k f)
    (off : ∀ i j, g i = g j → B i j = 0)
    (q : u.Correct k s.slots (gram s.rows b) (s.rows *ᵥ p)) :
    ∃ w : Board k (s.combine k u), w.exact ((Table.node g R B k f).rise k l) (allOf a) := by
  subst b p
  have z := s.prepare t y m off
  let w := s.board z q
  exact ⟨w,(s.solve z q w).substitute (t.decompose _) m (source_support w)⟩

end Shelf

end
end FastLDMI.Global.Finder
