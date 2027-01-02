import NR15.Tier.TeHandle
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}
open NR53.Repair
variable {K : Matrix (Fin n) (Fin n) F} {σ : Option (Fin n × Fin n)}
  {f : Fin n → F}
local notation "px" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "py" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst (hopBack x)))))
local notation "rx" => startHubs R (Prod.fst (Prod.fst x))
local notation "ry" => w.peel.hubs
local notation "M" => TickMatrix w
local notation "d" => elapsed x

local notation "sy" => startHubs ry (Prod.fst (Prod.fst (hopBack x)))
local notation "az" => Prod.fst (Prod.snd (Prod.fst (Prod.fst x)))
variable {t l : ℕ} {u : Moment F} {A : ArrayIn F}


structure Ready (w : Look R x P) (color : Fin n → Bool) (h : Fin n) : Prop where
  core : Core w.guide color h
  zone : Range (startHubs R x.1.1) color h
  switch : w.guide.point h ≠ h → color (w.guide.point h) ≠ color h

structure Ground (R : Hubs D H) (x : Cabinet F) (color : Fin n → Bool) (h : Fin n)
    (K : Matrix (Fin n) (Fin n) F) (σ : Option (Fin n × Fin n)) : Prop where
  tight : Tight n x
  depths : ∀ i, TrueDepth (piles n x i)
  panel : Panel (startHubs R x.1.1) K D.B
  handle : Handle (startHubs R x.1.1) color h σ
  graded : Graded D.B color Bool.not
  mono : ∃ b, MonoRow color b D.c

theorem source_next (w : Look R x P) : w.peel.family.c = TickMatrix w *ᵥ D.c := by
  rw [TickMatrix,← Matrix.mulVec_mulVec,slide_vector,unfold_ray]
  rfl

theorem Ground.next (v : Ground R x color h K σ) (a : Fire w color h)
    (y : Panel sy (twist M K) w.peel.family.B)
    (r : Graded w.peel.family.B color Bool.not) (z : ∃ b, MonoRow color b w.peel.family.c) :
    Ground ry (hopBack x) color h (twist M K) σ := by
  refine ⟨v.tight.advance v.depths w,StepView.next_depth w v.depths,y,?_,r,z⟩
  have q := a.shift v.handle v.tight
  have q' : Shifted rx sy σ color h px py M d :=
    ⟨q.same,q.keep,q.boss,q.wage,q.lower,q.slide⟩
  apply v.handle.next v.panel w.state.root.scene q' y
  · rw [← source_next w]
    exact w.next.root.scene
  intro i j p
  obtain ⟨e,b⟩ := (a.handle v.handle v.tight).2 _ _ p
  exact ⟨⟨⟨e.left,e.right,e.diff,e.only⟩,e.fst,e.snd,e.other⟩,b⟩

theorem Ground.zero (v : Ground R x color h K σ) (a : Stacked R x P) :
    measure σ K D.c h ≠ 0 := v.handle.nonzero v.panel a.root.scene

def alarm (w : Look R x P) :=
  w.guide.Event D.B D.c (evalAt n x.1.1.1.2) x.1.1.2.1
    (fun i => due (armed x) (contact x) i.val) (elapsed x)

theorem shield (w : Look R x P) :
    Protected w.guide D.B D.c px az d (alarm w) := Protected.of_safe w.safe id

theorem open_alarm (a : w.opening (w.parts.ofAxis i)) : alarm w := by
  left
  refine ⟨w.guide.stage.pin i,?_⟩
  have y : w.guide.stage.level (w.guide.stage.pin i) = 1 ∧
      endsAt (piles n x (w.guide.stage.pin i)) d := a
  dsimp only
  rw [w.limit_at,ite_eq_left ⟨y.1,w.guide.stage.fixed _⟩,limitOf,ite_eq_right y.2.1.ne',y.2.2]

end NR15.Chamber
