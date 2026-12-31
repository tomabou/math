import NR53.Growing
import NR53.Journey

/-! Connect the exterior invariant to the exact arrays and the
equality graph at each scan. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x x' : Packet F} {a : Desk F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}
variable {v : Fin n → F} {r u : ℤ}

section

def paint (n : ℕ) (y : Drive F) (i : Fin n) : ℤ :=
  if side (small n y.1.1.1.2) i then 1 else -1

omit [Field F] [DecidableEq F] in
theorem paint_odd (i : Fin n) : paint n y i % 2 = 1 := by
  unfold paint; split <;> decide

structure Sound (R : Hubs D H) (y : Drive F) (P : H → FamilyOut F (Fin n)) : Prop where
  shape : Shape R (evalAt n y.1.2) (paint n y) P
  clean : NoInside R D.B
  plain : ∀ w : Inspection R y, Plain w.res (evalAt n y.1.2) (paint n y) P

def seedParts (R : Hubs D H) (y : Drive F) :=
  leaves R (evalAt n y.1.2) (paint n y)

theorem seed_sound (c : NoInside R D.B) : Sound R y (seedParts R y) :=
  ⟨Shape.start paint_odd,c,fun _ _ _ => rfl⟩

namespace OnRoot
variable (e : OnRoot R y)
include e

omit [DecidableEq F] [Fintype U] in
theorem priced :
    Wedge.Compatible (evalAt n y.1.2) (paint n y) (matrixForm D.form)
      (matrixForm (trimmed D y.1.2).form) := by
  intro i
  constructor
  · intro j h
    rw [matrix_at] at h
    refine ⟨e.pair i j h,?_⟩
    unfold paint
    rw [e.data.color i j h]
    cases side (small n y.1.1.1.2) i <;> decide
  · intro j; rw [matrix_at,matrix_at,trim_at]; rfl

omit [DecidableEq F] [Fintype U] in
theorem one_color :
    ∃ q : ℤ × ℤ, ∀ i, eqRow D y i ≠ 0 → (evalAt n y.1.2 i,paint n y i) = q := by
  obtain ⟨k,m⟩ := e.lit.mono
  refine ⟨(-y.2.1,if k then 1 else -1),fun i h => ?_⟩
  have l : side (small n y.1.1.1.2) i = k := m i h
  exact Prod.ext (e.scene.mono i h) (by simp [paint,l])

omit [DecidableEq F] [Fintype U] in
theorem tariff :
    Tariff ((trimmed D y.1.2).inputRow (eqRow D y)) (evalAt n y.1.2)
      y.2.1 (matrixForm D.form) D.c := by
  refine ⟨fun i => ⟨fun j b => ?_,(e.priced i).tight⟩,e.base,rfl⟩
  rw [matrix_at] at b
  exact ⟨e.pair i j b,rfl⟩

end OnRoot

namespace Inspection
variable (w : Inspection R y)

def nextParts (P : H → FamilyOut F (Fin n)) :=
  w.guide.outputs D.form (evalAt n y.1.2) (paint n y) (travel y).2 P

theorem shape_next (m : Sound R y P) :
    Shape w.parts (w.guide.advance (evalAt n y.1.2) (travel y).2)
      (paint n y) (w.nextParts P) :=
  w.guide.shape_step D.form ⟨m.shape.real,m.shape.place⟩ paint_odd w.pos
    w.root.priced w.root.one_color

theorem sound_next (m : Sound R y P) : Sound w.parts (later y) (w.nextParts P) := by
  constructor
  · rw [w.price]; exact w.shape_next m
  · exact w.guide.clean D.form D.c
  · intro a
    rw [w.price]
    exact w.guide.simple_after a.res D.form (w.root.end_time w.view w.pos).arrives
      (fun _ => rfl) (fun _ => rfl)

end Inspection

end

/-! One common trace and independent readout theorems for every
trial. The price predicates refer to the original supports. -/
section

def fees (_R : Hubs D H) (P : H → FamilyOut F (Fin n)) (v : Fin n → F) :=
  Costs (Join P Set.univ) (matrixForm D.form) D.c v

def quote (y : Drive F) (v : Fin n → F) (r : ℤ) :=
  Bid (evalAt n y.1.2) y.2.1 v r

omit [DecidableEq F] in
theorem quote.nonzero (e : quote y v r) : v ≠ 0 := by
  obtain ⟨i,a,_⟩ := e.2
  exact fun h => a (by rw [h]; rfl)

namespace Inspection
variable (w : Inspection R y)

theorem fees_next (m : Sound R y P) (v : Fin n → F) :
    fees w.parts (w.nextParts P) (w.guide.pullRow v) = fees R P v :=
  w.guide.same_costs D.form ⟨m.shape.real,m.shape.place⟩ (m.plain w)
    paint_odd m.clean D.c v (travel y).2

theorem jump (m : Sound R y P) (e : quote y v r) :
    ∃ z, quote (later y) (w.guide.pullRow v) z ∧
      Jump (fees R P v) (travel y).2 r z := by
  obtain ⟨z,b⟩ := bid_exists (y.2.1 - (travel y).2)
    (w.guide.pull_ne e.nonzero) (p := w.guide.advance (evalAt n y.1.2) (travel y).2)
  refine ⟨z,?_,?_⟩
  · unfold quote
    rw [w.price]
    exact b
  · have a := w.root.end_time w.view w.pos
    rw [← w.fees_next m v]
    exact a.jump w.safe (fun k => Or.inl rfl) (w.shape_next m).real e b

end Inspection

def trialRow (n : ℕ) (x : Packet F) (k : ℕ) := plainRow n (x.2.2 k)

theorem Journey.transport {k : ℕ} (j : Journey R x x') (b : k < x.2.1)
    (m : Sound R x.1 P) (e : quote x.1 (trialRow n x k) r) :
    ∃ u, quote x'.1 (trialRow n x' k) u ∧
      Jump (fees R P (trialRow n x k)) x.1.2.2.1 r u := by
  induction j generalizing r with
  | @stop U H _ _ D R x q h =>
    refine ⟨r,e,le_rfl,?_,Or.inl (by simp [h])⟩
    rintro w ⟨d,z,t,v,f⟩
    exact (q.tariff.test e (v.bound (fun i _ => m.shape.real i)).1).1 f
  | @step U H _ D R x v w _ ih =>
    obtain ⟨t,a,l⟩ := w.jump m e
    have p : trialRow n (hop x) k = w.guide.pullRow (trialRow n x k) :=
      w.root.updated w.view x.2.2 _ _ b
    have u : quote (hop x).1 (trialRow n (hop x) k) t := by rw [p]; exact a
    obtain ⟨z,y,g⟩ := ih b (w.sound_next m) u
    rw [p,w.fees_next m] at g
    refine ⟨z,y,?_⟩
    have t' := l.add g
    change Jump _ ((travel x.1).2 + (x.1.2.2.1 - (travel x.1).2)) _ _ at t'
    rwa [Nat.add_sub_of_le w.le] at t'

end

end NR53.Front
