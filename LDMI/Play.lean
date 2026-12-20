import LDMI.Prepare

/-! A search followed either by a positive dual update, an explicit
infeasibility return, or the augmented mask. A scan never tests for
the existence of a matching or an optimal solution. -/
open Finset
namespace LDMI
abbrev Desk (V K W : Type*) := State V K W × (V → Menu V)
abbrev Decision (V K W : Type*) := Option (State V K W × Finset V)
abbrev Round (V K W : Type*) := Desk V K W ⊕ Decision V K W

variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {t T : Wood V} {x y i j k h b u v g : V} {z : Site V} {U : V → Menu V}
  {base : V} {w : Sweep V} {n : ℕ} {A B : Stop I z} {S : Finset V}
set_option linter.unusedSectionVars false

def DecisionOk (I : Problem V K W) (S : Finset V) : Decision V K W → Prop
  | some p => p.1.S = S ∧ Boost I p.1 p.2 ∧ Stock I p.1
  | none => I.Spec none

def Leads {I : Problem V K W} {z : Site V} (r : State V K W) (U : V → Menu V)
    (D : Stop I z) :=
  z.running r ∧ ∃ R t, Peeling I z r R ∧ Stages I z R t D.r D.t ∧
    t.seen = ∅ ∧ t.guide = U

theorem Leads.roots (m : Leads r U A) : A.r.S = r.S := by
  obtain ⟨_,_,e,p,_⟩ := m.2; exact p.req.trans e.req

theorem Leads.immediate (m : Leads r U A) (q : ∀ k ∈ z.top r, 0 < r.d.q k) :
    ∃ t, Stages I z r t A.r A.t ∧ t.guide = U := by
  obtain ⟨R,t,e,p,_,g⟩ := m.2
  exact ⟨t,e.clean q ▸ p,g⟩

def Outcome (I : Problem V K W) (r : State V K W) (z : Site V) (U : V → Menu V) :
    Round V K W → Prop
  | .inl x => ∃ D : Stop I z, Leads r U D ∧ x = (D.next,D.t.guide)
  | .inr x => z = .all ∧ DecisionOk I r.S x

variable [DecidableEq K]

def Sweep.resolve (w : Sweep V) (f : Frame V) (z : Site V) (p : Report V K W) : Round V K W :=
  match p.2.2 with
  | some P => .inr (some (p.1,P))
  | none =>
    match w.width f z p.1 p.2.1 with
    | none => .inr none
    | some δ => .inl (p.1.move z p.2.1 δ,p.2.1.guide)

def Sweep.play (w : Sweep V) (base : V) (f : Frame V) (z : Site V) (x : Desk V K W) :=
  let R := w.prepare base f z x.1
  w.resolve f z (w.search base f z R x.2)

theorem Searched.resolve {p : Report V K W} (s : Searched I R z U p)
    (e : Peeling I z r R) (run : z.running r) (w : Sweep V) :
    Outcome I r z U (w.resolve I.f z p) := by
  have a := s.answer
  unfold Sweep.resolve
  cases b : p.2.2 with
  | some P =>
    rw [b] at a
    obtain ⟨ez,g⟩ := a
    subst z
    exact ⟨rfl,s.roots.trans e.req,g,s.forest.equip.stock g.old⟩
  | none =>
    rw [b] at a
    have halt : Halt I p.1 z p.2.1 := a
    cases u : w.width I.f z p.1 p.2.1 with
    | none => exact halt.no_solution (Sweep.none_width u)
    | some δ =>
      obtain ⟨q,l⟩ := halt.step u
      let D : Stop I z := ⟨p.1,p.2.1,δ,halt,q,l⟩
      obtain ⟨t,v,g,h⟩ := s.path
      exact ⟨D,⟨run,R,t,e,h,v,g⟩,rfl⟩

theorem Waiting.play (a : Waiting I r z U) (w : Sweep V) (base : V) :
    Outcome I r z U (w.play base I.f z (r,U)) := by
  obtain ⟨p,g⟩ := a.prepare w base
  exact (g.search w base).resolve p a.run w

end LDMI
