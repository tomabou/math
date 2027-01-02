import NR15.Root.HxEngine
import NR15.Root.HtPlan

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}

open NR15.Control (Plan)
open Glide (Trigger)
variable {σ μ : ℝ} {d : ℕ}

namespace Engine
open Guard
variable (a : Engine H c δ d μ)

abbrev Register (H : Kit F) :=
  (ℕ × (Size × ((NR53.Input F × Phase.TreeData) × Digit.Bare F) × Grid F) × Mem ℕ) × H.X

def lives (c : ℕ) (t : Stage F) (u : Cell H) := u.body.t = t ∧ u.Stable c

def can (c : ℕ) (u : Cell H) (g : ℕ) :=
  u.Stable c ∧ u.body.j < maxClock u.body.t ∧ 0 < g ∧ g ≤ u.body.t.rows

def trial (u : Cell H) (g : ℕ) (h : can c u g) : Trial H c :=
  ⟨u,h.1,h.2.1,g,h.2.2.1,h.2.2.2⟩

def run (u : Cell H) (g : ℕ) : (ℕ × Cell H) × ℝ :=
  if h : can c u g then
    let x := trial u g h
    ((a.number x,a.next x),a.fee x)
  else ((0,u),1)

theorem run_eq (u : Cell H) (g : ℕ) (h : can c u g) :
    a.run u g = ((a.number (trial u g h),a.next (trial u g h)),a.fee (trial u g h)) :=
  dite_eq_left h

theorem can_of {u : Cell H} {g : ℕ} (h : lives c t u) (v : u.body.j < maxClock t)
    (p : 0 < g) (y : g ≤ t.rows) : can c u g :=
  ⟨h.2,h.1.symm ▸ v,p,h.1.symm ▸ y⟩

theorem run_paid (U : I → Stage F) (J : I → Cell H) (G : I → ℕ)
    (h : ∀ i, lives c (U i) (J i)) (v : ∀ i, (J i).body.j < maxClock (U i))
    (p : ∀ i, 0 < G i) (y : ∀ i, G i ≤ (U i).rows) :
    Paced F (fun i => ((J i).code,G i))
      (fun i => ((a.run (J i) (G i)).1.1,(a.run (J i) (G i)).1.2.code))
      (fun i => (a.run (J i) (G i)).2) (fun i => (U i).limit a.limit) := by
  have q (i) := can_of (h i) (v i) (p i) (y i)
  let T i := trial (J i) (G i) (q i)
  refine ((a.step.pull T).mono ?_ |>.cap ?_).congr ?_
  · intro i;rw [a.run_eq _ _ (q i)]
  · intro i;rw [←(h i).1];exact le_rfl
  intro i;rw [a.run_eq _ _ (q i)]

def system : System F (Cell H) (Register H) where
  code _ u := u.code
  read t u := t.read u.body.x
  shown t u := t.read (Glide.showAt u.body)
  tick u := u.body.j
  ok := lives c
  limit t := t.limit a.limit
  ask _ u g := (a.run u g).1
  bill _ u g := (a.run u g).2
  show_eq t u h := by
    obtain ⟨rfl,_⟩ := h
    exact u.body.marked.trimmed
  move t u g h v p y := by
    have e := can_of h v p y
    obtain ⟨rfl,_⟩ := h
    rw [a.run_eq _ _ e]
    have z := a.success (trial u g e)
    exact ⟨⟨z.stage,z.valid⟩,z.tick,z.dual,z.answer⟩
  one t u g h v p y := by
    have e := can_of h v p y
    rw [a.run_eq _ _ e]
    exact (a.success _).low
  paid U J G := a.run_paid U J G

theorem ask (t : Stage F) (u : Cell H) (g : ℕ)
    (h : a.system.allowed t u g) (p : 0 < g) (y : g ≤ t.rows) :
    a.system.bill t u g + (a.system.ask t u g).2.credit δ a.k ≤
      u.credit δ a.k + a.C.call t g + a.C.flip t*(a.system.changed t u g).card := by
  have e := can_of h.1 (h.2.room p y) p y
  have eq : u.body.t = t := h.1.1
  subst t
  unfold System.changed
  dsimp only [system]
  rw [a.run_eq _ _ e]
  exact a.step_cost (trial u g e)

def can_shift (c : ℕ) (u : Cell H) :=
  u.Stable c ∧ u.body.j < maxClock u.body.t ∧
    Summit.Clear u.body.t (u.body.t.read (Glide.showAt u.body)) ∧
    4096*h₀ u.body.t < (u.body.t.read (Glide.showAt u.body)).live.card

def trigger (u : Cell H) (h : can_shift c u) : Trigger H c :=
  ⟨⟨u.body,h.1.1,h.2.1,h.2.2.1,h.2.2.2⟩,u.s,h.1.2⟩

def jump (u : Cell H) : (ℕ × Cell H) × ℝ :=
  if h : can_shift c u then
    let x := trigger u h
    ((x.cap,a.after x),a.charge x)
  else ((0,u),1)

theorem jump_eq (u : Cell H) (h : can_shift c u) :
    a.jump u = (((trigger u h).cap,a.after (trigger u h)),a.charge (trigger u h)) :=
  dite_eq_left h

theorem eligible {u : Cell H} (h : Good a.system t u)
    (z : 4096*h₀ t < (a.system.shown t u).live.card) : can_shift c u := by
  obtain ⟨e,w⟩ := h.ok
  change u.body.t = t at e
  subst t
  exact ⟨w,h.room,h.clear,z⟩

def helm : Helm a.system a.C where
  limit := a.limit
  same _ := rfl
  fst := a.first
  credit _ u := u.credit δ a.k
  cap t := 4096*h₀ t
  move _ u := (a.jump u).1
  cost _ u := (a.jump u).2
  initial t := ⟨⟨a.opens.stage t,a.first_valid t⟩,a.opens.clock t,a.opens.first t,a.first_credit t⟩
  hold _ u e := add_nonneg e.2.1.fee (a.program.bounded _ _ _ e.2.2).1
  ask := a.ask
  advance t u h z := by
    have e := a.eligible h z
    have w : u.body.t = t := h.ok.1
    subst t
    rw [a.jump_eq _ e]
    have f := a.advance (trigger u e)
    exact ⟨⟨f.change.stage,f.keep⟩,f.change.clock,f.change.shift,
      ((trigger u e).covers a.pos.le).trans f.room,a.shift_cost (trigger u e)⟩

end Engine
end NR15.Root.High
