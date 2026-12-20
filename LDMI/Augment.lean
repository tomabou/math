import LDMI.Repair

/-! A complete augmentation. All route data may be released on
entry. The only data supplied by the successful search are the
state and the mask of the augmenting set. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {P : Finset V} {c : V → V}
set_option linter.unusedSectionVars false

def pruneOne (f : Frame V) (P : Finset V) (r : State V K W) (b : V) :=
  if b ∈ r.d.cuts ∧ b ∉ P ∧ r.d.q b = 0 then r.expand f b else r

def State.prune (r : State V K W) (w : Sweep V) (f : Frame V) (P : Finset V) :=
  w.seq.foldl (pruneOne f P) r

theorem Boost.prune_aux (g : Boost I r P) (s : Stock I r) (l : List V)
    (cover : ∀ b ∈ r.d.cuts, b ∉ P → r.d.q b = 0 → b ∈ l) :
    let R := l.foldl (pruneOne I.f P) r
    R.S = r.S ∧ Prepared I R P := by
  induction l generalizing r with
  | nil =>
    refine ⟨rfl,⟨g,s,?_⟩⟩
    intro b hb n
    exact (g.old.valid.pos b hb).lt_of_ne fun e => List.not_mem_nil (cover _ hb n e.symm)
  | cons b l ih =>
    simp only [List.foldl_cons,pruneOne]
    by_cases a : b ∈ r.d.cuts ∧ b ∉ P ∧ r.d.q b = 0
    · rw [if_pos a]
      have e : Expand I r b := ⟨g.old,a.1,a.2.2⟩
      refine ih (e.boost g a.2.1) (e.stock s) ?_
      intro k hk n h
      exact (List.mem_cons.mp (cover k (e.oldcut hk) n h)).resolve_left (mem_erase.mp hk).1
    · rw [if_neg a]
      refine ih g s ?_
      intro k hk n h
      exact (List.mem_cons.mp (cover k hk n h)).resolve_left (by rintro rfl; exact a ⟨hk,n,h⟩)

theorem Boost.pruned (g : Boost I r P) (s : Stock I r) (w : Sweep V) :
    (r.prune w I.f P).S = r.S ∧ Prepared I (r.prune w I.f P) P :=
  g.prune_aux s w.seq (fun _ _ _ _ => w.all _)

variable [DecidableEq K]

def State.augment (r : State V K W) (w : Sweep V) (base : V) (f : Frame V) (c : V → V)
    (P : Finset V) :=
  let R := r.prune w f P
  let m := w.partner base R.A P
  let l := R.d.order w
  let u := R.subdivisions w base f P c l m
  let B := w.ppt base u.A (f.wide c P (R.d.pos ∩ P))
  (R.shift f c P u B).repair w base f l

theorem Boost.augment (g : Boost I r P) (s : Stock I r) (e : Mirror I.f c)
    (w : Sweep V) (base : V) :
    Repaired I r.S (r.augment w base I.f c P) := by
  obtain ⟨eq,p⟩ := g.pruned s w
  obtain ⟨m,h,_⟩ := p.rigid
  have a := p.divided e (p.old.lam.schedule w) (w.partner_correct base p.old.alt h) w base
  rw [← eq]
  exact (a.full.shift w base).repair w base

end LDMI
