import FastLDMI.Window.Embed

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

namespace Arrival
variable (w : Arrival x t)
include w

theorem reads (m : x.m h = h) (b : below x h = some (y,f)) (v : x.m i = h)
    (a : z.on (inl h)) :
    z.read (display x t) (drift x) (inl h) (inl i) = exactRow y.q h f i := by
  obtain ⟨_,_,_,_,p⟩ := w.pending
  obtain ⟨_,_,e,_,q,_⟩ := p.opened b
  rw [m] at e
  have k := w.local_move m b v
  have l : below x i = some (y,f) := (below_eq (v.trans m.symm)).trans b
  by_cases u : i = h
  · subst i
    simp [Trace.read,a,display,problem,Motion.head,k,drift,shear,Decision.rate,undo,m,exactRow,e]
  have c := q i (v.trans m.symm)
  have n := q h rfl
  simp [Trace.read,a,display,problem,Motion.head,k,drift,shear,Decision.rate,undo,
    exactRow,l,c,n,v,Ne.symm u]

theorem hub_left (m : x.m h = h) (b : below x h = some (y,f)) {j : H V} :
    (display x t).hub j = inl h ↔ ∃ i, x.m i = h ∧ j = inl i := by
  cases j with
  | inr j => simp [display,problem,Motion.head]
  | inl i =>
    by_cases p : x.m i = h
    · simp [display,problem,Motion.head,w.local_move m b p,p]
    by_cases n : i ∈ t <;> simp [display,problem,Motion.head,n,p]

theorem parent {T : H V → Finset (H V)} (m : x.m h = h) (b : below x h = some (y,f))
    (r : z.Ordered (display x t)) (a : z.on (inl h)) :
    let g := (z.roster (display x t) (drift x) T).border (display (release x) t) (z.via (inl h))
    g (inl h) = 0 ∧ ∃ i, x.m i = h ∧ g (inl i) ≠ 0 := by
  have k := (w.hub_left m b).mpr ⟨h,m,rfl⟩
  have u := r.assigned _ a
  obtain ⟨i,v,e⟩ := (w.hub_left m b).mp (u.trans k)
  have p := (r.links _ a).2.1
  have n := r.passive _ a
  dsimp only
  rw [e] at p n
  cases g : z.via (inl h) with
  | none => rw [g] at p; exact (p rfl).elim
  | some j =>
    rw [g] at p
    exact ⟨if_pos a,i,v,by simpa [Roster.border,Trace.roster,Trace.edge,n,Trace.row] using p⟩

end Arrival

end
end FastLDMI.Gliding
