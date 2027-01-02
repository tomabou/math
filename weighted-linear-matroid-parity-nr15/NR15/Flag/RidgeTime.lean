import NR15.Flag.RidgePath
/-! Chronological coordinates are local to the lower endpoint.
Appending a higher slot does not disturb any old coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

def pos (p : Level.Sound n x) (q : Slot x) := #(cone p q) - 1

theorem count (p : Level.Sound n x) (q : Slot x) : #(cone p q) = pos p q + 1 := by
  have w := card_pos.mpr (show (cone p q).Nonempty from ⟨q,mem_cone.mpr (.self _ _)⟩)
  unfold pos
  omega

theorem under.later (u : under p q r) (h : q ≠ r) : pos p r < pos p q := by
  have z : cone p r ⊂ cone p q := by
    refine ⟨fun s m => mem_cone.mpr (u.trans (mem_cone.mp m)),?_⟩
    intro w
    exact h (u.antisymm (mem_cone.mp (w (mem_cone.mpr (.self _ _)))))
  have a := card_lt_card z
  rwa [count,count,Nat.add_lt_add_iff_right] at a

theorem under.time (u : under p q r) : pos p r ≤ pos p q :=
  (eq_or_ne q r).elim (fun h => h ▸ le_rfl) (fun h => (u.later h).le)

theorem under.time_iff (u : under p q r) (v : under p q s) :
    pos p s ≤ pos p r ↔ under p r s := by
  refine ⟨fun h => u.total v ?_,fun h => h.time⟩
  by_contra! k
  exact h.not_gt ((v.total u k.le).later (fun e => k.ne (congrArg top e)))

theorem under.equal_time (u : under p q r) (v : under p q s) (w : pos p r = pos p s) :
    r = s := ((u.time_iff v).mp w.ge).antisymm ((v.time_iff u).mp w.le)

theorem line.next (u : line p q r) : pos p q = pos p r + 1 := by
  have e : cone p q = insert q (cone p r) := by
    ext s
    rw [mem_insert,mem_cone,mem_cone]
    refine ⟨fun t => ?_,fun b => b.elim (fun h => h.symm ▸ under.self _ _) u.under.trans⟩
    rcases eq_or_ne q s with h|h
    · exact .inl h.symm
    obtain ⟨k,a,b⟩ := step t h
    exact .inr ((heavy_unique (same_child a) (same_child u)) ▸ b)
  have v : q ≠ r := by intro h; have := u.1.bot; simp [h] at this
  have f : q ∉ cone p r := fun a => v (u.under.antisymm (mem_cone.mp a))
  have z := congrArg card e
  rwa [card_insert_of_notMem f,count,count,Nat.add_right_cancel_iff] at z

theorem line.exists_iff : (∃ r, line p q r) ↔ 0 < pos p q := by
  constructor
  · rintro ⟨r,u⟩; rw [u.next];omega
  intro h
  obtain ⟨r,w,g⟩ := exists_mem_ne (s:=cone p q) (by rw [count];omega) q
  obtain ⟨s,b,_⟩ := step (mem_cone.mp w) (Ne.symm g)
  exact ⟨s,b⟩

theorem at_time (u : k ≤ pos p q) : ∃! r, under p q r ∧ pos p r = k := by
  suffices ∃ r, under p q r ∧ pos p r = k by
    obtain ⟨r,a,b⟩ := this
    exact ⟨r,⟨a,b⟩,fun _ l => l.1.equal_time a (l.2.trans b.symm)⟩
  induction q using WellFounded.induction (measure (pos p)).wf with
  | h q ih =>
    rcases lt_or_eq_of_le u with a|a
    · obtain ⟨s,v⟩ := line.exists_iff.mpr (lt_of_le_of_lt (Nat.zero_le _) a)
      have m := v.next
      obtain ⟨r,b,e⟩ := ih s (show pos p s < pos p q by omega) (by omega)
      exact ⟨r,v.under.trans b,e⟩
    exact ⟨q,.self _ _,a.symm⟩

def cell (p : Level.Sound n x) (q : Slot x) (k : ℕ) :=
  if h : k ≤ pos p q then (at_time h).choose else q

theorem current (u : k ≤ pos p q) : under p q (cell p q k) ∧ pos p (cell p q k) = k := by
  rw [cell,dite_eq_left u]
  exact (at_time u).choose_spec.1

theorem cell_here (u : under p q r) : cell p q (pos p r) = r :=
  (current u.time).1.equal_time u (current u.time).2

theorem adjacent (u : k < pos p q) : line p (cell p q (k+1)) (cell p q k) := by
  obtain ⟨a,b⟩ := current (k:=k+1) u
  obtain ⟨r,w⟩ := line.exists_iff.mpr (show 0 < pos p (cell p q (k+1)) by rw [b]; omega)
  have v := w.next
  have m := current (k:=k) u.le
  exact (a.trans w.under).equal_time m.1 (by rw [m.2]; exact Nat.succ.inj (v.symm.trans b)) ▸ w

end NR15.Flag.Aux.Ridge

