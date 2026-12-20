import LDMI.Cache

/-! Scanning the active subgraph for the first contact or growth
edge. The two projections are selected in the specified priority. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {t : Wood V} {x y i j k h b u v g : V} {z : Site V} {J S P : Finset V}
  {ρ : Mat V W} {base : V} {w : Sweep V}
set_option linter.unusedSectionVars false

def Sweep.lt (w : Sweep V) (i j : V) := decide (w.seq.idxOf i < w.seq.idxOf j)

structure Growth (I : Problem V K W) (r : State V K W) (z : Site V) (t : Wood V)
    (x y : V) : Prop extends Reach I r z t x y where
  first : ∀ i j, Reach I r z t i j → ¬t.lt i x

variable [DecidableEq K]

def Sweep.hitPair (w : Sweep V) (base : V) (p : V → V → Bool) (lt rt : V → V → Bool) :=
  let q := w.lex p lt rt base
  if p q.1 q.2 then some q else none

def Sweep.contact (w : Sweep V) (base : V) (r : State V K W) (ρ : Mat V W) (t : Wood V) :=
  w.hitPair base (contactAt r ρ t) t.lt t.lt

def Sweep.growth (w : Sweep V) (base : V) (f : Frame V) (r : State V K W)
    (ρ : Mat V W) (z : Site V) (t : Wood V) :=
  w.hitPair base (reachAt f r ρ z t) t.lt w.lt

namespace Cache
variable (q : Cache I.f r ρ) (f : Forest I r z t)
include q f

theorem contact_spec (w : Sweep V) (base : V) : ∀ i j, Contact r t i j →
    ∃ u v, w.contact base r ρ t = some (u,v) ∧ Meet r t u v := by
  intro i j e
  let p := contactAt r ρ t
  have row : ∀ x, Sweep.row p x ⊆ t.active := fun _ _ m =>
    ((q.contact f).mp (Sweep.mem_row.mp m)).right
  have rows : Sweep.rows p ⊆ t.active := by
    intro x m
    obtain ⟨y,n⟩ := Sweep.mem_rows.mp m
    exact ((q.contact f).mp n).left
  obtain ⟨hit,a,b⟩ := w.lex_spec (p := p) base (f.ord.sub rows) (fun x => f.ord.sub (row x))
    ⟨i,j,(q.contact f).mpr e⟩
  have m := (q.contact f).mp hit
  have n := a _ _ ((q.contact f).mpr (m.symm f.alt))
  have o := (f.ord.trich _ m.left _ m.right (f.alt.ne m.edge.1)).resolve_right n
  exact ⟨_,_,if_pos hit,m,o,fun _ _ g => a _ _ ((q.contact f).mpr g),
    fun _ g => b _ ((q.contact f).mpr g)⟩

theorem meet (a : w.contact base r ρ t = some (x,y)) : Meet r t x y := by
  have e : Contact r t x y := by
    apply (q.contact f).mp
    unfold Sweep.contact Sweep.hitPair at a
    dsimp only at a
    split at a <;> grind
  obtain ⟨u,v,h,g⟩ := q.contact_spec f w base _ _ e
  have z := Option.some.inj (h.symm.trans a)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
  exact g

theorem no_contact (a : w.contact base r ρ t = none) : ∀ i j, ¬Contact r t i j := by
  intro i j g
  obtain ⟨_,_,h,_⟩ := q.contact_spec f w base _ _ g
  rw [a] at h; contradiction

theorem reach_spec (w : Sweep V) (base : V) : ∀ i j, Reach I r z t i j →
    ∃ x y, w.growth base I.f r ρ z t = some (x,y) ∧ Growth I r z t x y := by
  intro i j e
  let p := reachAt I.f r ρ z t
  have rows : Sweep.rows p ⊆ t.active := by
    intro x m
    obtain ⟨y,n⟩ := Sweep.mem_rows.mp m
    exact ((q.reach f).mp n).act
  obtain ⟨hit,a,_⟩ := w.lex_spec (p := p) base (f.ord.sub rows) (rt := w.lt)
    (fun _ => w.ordered _) ⟨i,j,(q.reach f).mpr e⟩
  exact ⟨_,_,if_pos hit,(q.reach f).mp hit,fun _ _ g => a _ _ ((q.reach f).mpr g)⟩

theorem growth (a : w.growth base I.f r ρ z t = some (x,y)) : Growth I r z t x y := by
  have e : Reach I r z t x y := by
    apply (q.reach f).mp
    unfold Sweep.growth Sweep.hitPair at a
    dsimp only at a
    split at a <;> grind
  obtain ⟨u,v,h,g⟩ := q.reach_spec f w base _ _ e
  have z := Option.some.inj (h.symm.trans a)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
  exact g

theorem no_growth (a : w.growth base I.f r ρ z t = none) : ∀ i j, ¬Reach I r z t i j := by
  intro i j g
  obtain ⟨_,_,h,_⟩ := q.reach_spec f w base _ _ g
  rw [a] at h; contradiction
end Cache

end LDMI
