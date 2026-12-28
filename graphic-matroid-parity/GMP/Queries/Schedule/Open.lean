import GMP.Queries.Schedule.Laws

/-!
# Opening from the scalar routines
-/

namespace GMP.Queries.Schedule

open Levels Channels
open Epoch (Protocol)
open Anchor (Guide Item Tuple Entry Cuts Request Within tokens)
open Keys (Bit)

variable {R V Z : Type} {v : Kind} {b L h M a t m : ℕ} {s : Frame}
  {q : Picture R V v} {r : Routines R Z v.d b} {p : Protocol V (Item R) Z}
  {u u' : V} {z z' : Z} {P : Item R → Prop}

theorem CheckedAt.seen (e : CheckedAt r q p s L h) (n : Parameters s L h M a)
    (x : p.active u z P) : Seen r.clock z s L h (p.date u) (r.rate h) :=
  ⟨(e.clock x).1,(e.clock x).2,n.top,n.step⟩

theorem CheckedAt.opening (e : CheckedAt r q p s L h) (n : Parameters s L h M a)
    (x : p.active u z P) (fit : m ≤ M) (j : ℕ) (atEdge : s.W v j ∣ p.date u) :
    let g := q.guide s L j p.date u
    let y := r.level v j
    let c := cap h (r.rate h)
    (y.size z).1 = (z,h,g.scale) ∧ (y.size z).2 ≤ c ∧
    (∃ f, Emits y.past y.prior z g.C g.K c f ∧ Previous g f h) ∧
    (∃ f, Supply.Covers y.label z f P c ∧
      Supply.Admissible (s.layout v (s.W v j) m h).E g P f) := by
  have a := e.first x
  rw [← aligned v atEdge] at a
  have g := e.view x _ (selected v (s.W v j) (p.date u))
  have k := e.seen n x
  obtain ⟨size,work⟩ := k.size v j
  obtain ⟨past,cost⟩ := k.past v j
  obtain ⟨f,c₁,c₂⟩ := a.old
  refine ⟨size,work.trans (fee_cap _ _),⟨f,⟨past,cost.trans (fee_cap _ _),?_⟩,
    ⟨n.old v,(n.space fit v j).token,?_,c₂⟩⟩,⟨_,?_,g.accepted n fit⟩⟩
  · intro c hc i hi
    exact ⟨(c₁ c hc i hi).1,(c₁ c hc i hi).2.1.trans (le_cap _ _)⟩
  · exact fun c hc i hi => (c₁ c hc i hi).2.2
  · exact fun i hi => ⟨(a.label i hi).1,(a.label i hi).2.trans (le_cap _ _)⟩

theorem CheckedAt.advance_one (e : CheckedAt r q p s L h) (n : Parameters s L h M a)
    (x : p.next u u' z z' P) (j : ℕ) (middle : ¬ s.W v j ∣ p.date u+1) :
    let g := q.guide s L j p.date
    let y := r.level v j
    ∃ f, Emits y.now y.cut z (g u).C (s.D v) (cap h (r.rate h)) f ∧
      Fresh (g u) (g u') f (s.D v) := by
  obtain ⟨day,active,_⟩ := p.after x
  have k := e.seen n active
  obtain ⟨fixed,f,cost,next⟩ := e.advance x _ (selected v (s.W v j) _)
  obtain ⟨now,work⟩ := k.now v j
  refine ⟨f,⟨now,work.trans (fee_cap _ _),?_⟩,⟨rfl,rfl,?_,?_,?_⟩⟩
  · intro c hc i hi
    exact k.supply (cost c hc i hi).1 (cost c hc i hi).2
  · simp only [Picture.guide,day,reference_step v middle,fixed]
  · intro c _
    simp only [Picture.guide,day]
    exact (spend (s.nested v j).child middle c (s.D v)).le
  · simp only [Picture.guide,day,reference_step v middle]
    exact next

end GMP.Queries.Schedule
