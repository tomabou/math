import FastLDMI.Window.Warm.One

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}

namespace Front
variable (h : Front C z E M q c p κ n P R s y) (α : (C.plan z E).FirstUp n i)
include h

include α

theorem paid (d : Kept C z E D s y.marks n)
    (v : y.agenda.assist.length+C.opened z i ≤ A)
    (w : Fintype.card V + (y.agenda.jobs.length+C.width z i) ≤ B) :
    ∃ t, Entry C z E M q c p κ A B P R i s t y (y.one C z p i) := by
  let g := C.issue z i
  let a := y.agenda.admit g.value (C.burst i)
  let b := y.introduce C z p i g.value
  let P₁ := P ∪ C.grants z i
  let R₁ := raiseSet R g.value (C.burst i)
  let x := a.value.close C.now p b.value g.value
  obtain ⟨⟨j,r⟩,c₁⟩ := h.launch α
  obtain ⟨a₁,a₂,a₃,c₂⟩ := h.good.admit g.value (C.burst i)
  change Preview C z E M q c p P R i s j b.value at r
  have e : Load a.value D P₁ R₁ A B := ⟨a₁,by unfold a; rw [a₃]; exact v,
    by unfold a; rw [a₂]; exact w⟩
  obtain ⟨t,t₁,t₂,t₃,t₄,c₃⟩ := r.operating.close e r.pending h.book.now
  have k := r.progress.then_go t₁
  obtain ⟨u,m,u₀,c₄⟩ := Marks.extend_ok
    (show C.plan z E = z.roster E C.value (C.grants z) from rfl)
    t₂.program k.persists h.book.ready h.stage α t₃ h.clean.valid
  have y₀ := d.advance h.clean.valid α (h.absent α.higher) k m
    (fun b => (r.hold b).advance r.operating.context.valid t₁) h.clean t₃
  obtain ⟨r₀,r₁⟩ := (r.price A B).chain t₄
  refine ⟨t,?_⟩
  simp only [Notebook.one,h.book.past.hub,h.operating.program.last,steps,
    List.length_nil,List.length_cons]
  refine ⟨⟨h.book,t₂,t₃,a₁,?_,u⟩,y₀,k,m,rfl,r₀,u₀,a₂,a₃,?_⟩
  · intro l f
    unfold raiseSet at f
    split at f
    · rename_i b
      rcases mem_union.mp f with y|y
      · exact h.pending _ y
      exact (h.book.same (h.book.offered.owned _ α.active _ y)).trans b
    exact h.pending _ f
  have c₄₀ := one_budget (c₀ := g.cost) c₂ c₁ c₃ c₄
  refine le_trans (le_trans (Nat.add_le_add_left (show 59 ≤ 60 by decide) _) c₄₀) ?_
  rw [r₁]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_add_left _ _) _)) _

end Front

end
end FastLDMI.Gliding
