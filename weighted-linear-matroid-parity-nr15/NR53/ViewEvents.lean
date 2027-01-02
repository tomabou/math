import NR53.ViewAdapter
import NR53.ViewShort

/-! The transition is one Code term, including reconstruction of the lane inputs. The virtual read price applies to every read, even to bookkeeping reads. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}

section
open Scope
variable {y : Drive F} {x : Cabinet F} {z : Carried F} {v : Held.Frame F} {r : ℕ}
open Skew Skew.Hubs Wedge

def RunsBlock (g : UnitScan F) (q : Code F (SceneArg (BatchArg F)) (Pocket F)) (C : ℕ) :=
  ∀ {a r n z t}, popSize (a,grids r a) = n →
    Returns g.step (expandStep (a,grids r a)) z t →
      ∃ k, Returns q ((a,r),n) (saveFour n z) k ∧ k ≤ C*(r+1)*(t+(n+1))

theorem block_program (g : UnitScan F) :
    ∃ (q : Code F (SceneArg (BatchArg F)) (Pocket F)) (C : ℕ), RunsBlock g q C := by
  obtain ⟨p,A,h⟩ := expand_program F
  obtain ⟨q,B,s⟩ := wrap (p.seq g.step) grids_wire Fixed.var
  refine ⟨q,B*(A+1),?_⟩
  intro a r n z t e f
  let u := (a,grids r a)
  have y : Returns (p.seq g.step) u z ((p.run u).2 + t) := by
    unfold Returns at *
    simp only [Code.run,(h u).1,f,u]
  obtain ⟨k,m,c⟩ := s (n:=n) y
  refine ⟨k,m,c.trans ?_⟩
  have b : (p.run u).2 ≤ A*(n+1) := by rw [← e];exact (h u).2
  have l : (p.run u).2 + t + (n+1) ≤ (A+1)*(t+(n+1)) := by
    rw [add_mul,one_mul,mul_add];omega
  exact (Nat.mul_le_mul_left _ l).trans_eq (by ring)

structure Engine (F : Type) [Field F] [DecidableEq F] where
  first : Code F (SceneArg (InitArg F)) (Pocket F)
  step : Code F (SceneArg (BatchArg F)) (Pocket F)
  A : ℕ
  B : ℕ
  C : ℕ
  g : UnitScan F
  seed : Code F (Data F × ℕ) (Carried F)
  uniform : ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Skew.Family F (Fin n) U}
    {R : Skew.Hubs D H} {x : Cabinet F} {P : H → Wedge.FamilyOut F (Fin n)}
    (w : Look R x P),
    ∃! y : Carried F × ℕ,
      Returns seed (litData x.1.1,logFactor n) y.1 y.2 ∧
      (∀ base, w.Initialized (initialOrder x) base y.1) ∧
      y.2 ≤ C*((n+1)*(x.1.1.1.1.1.2+1))
  start : Wraps seed openGrid initialUse first A
  next : RunsBlock g step B

theorem engine (F : Type) [Field F] [DecidableEq F] : Nonempty (Engine F) := by
  obtain ⟨p,C,f⟩ := initial_machine F
  obtain ⟨g⟩ := unit_scan F
  obtain ⟨a,A,h⟩ := wrap p open_wire fixed_initialUse
  obtain ⟨b,B,l⟩ := block_program g
  exact ⟨a,b,A,B,C,g,p,f,h,l⟩

end

/-! A stream of physical frames, stop times and tie records. Only valid axes of the top array are observed. The invariant does not assume any of the ranked results. -/
section
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}

section

abbrev Film (F : Type) :=
  (ℕ × ℕ) × (ℕ × Mem ℕ) × Mem (Dock F × Tops F) × Mem (ℕ × Alarm.Record)

abbrev FrameArg (F : Type) := (Film F × ℕ) × Pocket F

def firstArgs (a : Film F) : SceneArg (InitArg F) :=
  (((((a.2.2.1 0).1,a.2.1.1),a.1.2)),a.1.1)

def stepArgs (q : FrameArg F) : SceneArg (BatchArg F) :=
  let a := q.1.1
  let i := q.1.2
  let h := a.2.2.1 i
  let y := a.2.2.2 i
  let p : PageArg F := (h.1,(a.2.2.1 (i+1)).1,h.2,y.1)
  ((((p,a.2.1.1,a.2.1.2,y.2),q.2),a.1.2),a.1.1)

theorem first_fixed : Fixed F (firstArgs (F:=F)) := by
  have p := Fixed.var (F:=F) (X:=Film F)
  exact (((p.snd.snd.fst.get (.num 0)).fst.pair p.snd.fst.fst).pair p.fst.snd).pair p.fst.fst

theorem step_fixed : Fixed F (stepArgs (F:=F)) := by
  have q := Fixed.var (F:=F) (X:=FrameArg F)
  have a := q.fst.fst
  have i := q.fst.snd
  have p := a.snd.snd.fst
  have b := a.snd.fst
  have h := p.get i
  have y := a.snd.snd.snd.get i
  have f := h.fst.pair ((p.get (i.inc (.num 1))).fst.pair (h.snd.pair y.fst))
  exact (((f.pair (b.fst.pair (b.snd.pair y.snd))).pair q.snd).pair a.fst.snd).pair a.fst.fst

variable {a : Film F}

def Exhibit (a : Film F) (i : ℕ) (x : Cabinet F) :=
  ∃ v, Drawn a.1.2 x.1.1 v ∧ (a.2.2.1 i).1 = dock x.1.1 v

def TopsAt (a : Film F) (i : ℕ) (x : Cabinet F) :=
  ∀ j < a.1.1, (a.2.2.1 i).2 j = topValues x j

inductive Plays (a : Film F) : ℕ → Cabinet F → List Alarm.Record → Prop
  | done {i : ℕ} {x : Cabinet F} (old : Exhibit a i x) : Plays a i x []
  | step {i : ℕ} {x : Cabinet F} {d : Alarm.Record} {l : List Alarm.Record} (old : Exhibit a i x) (top : TopsAt a i x)
      (time : a.2.2.2 i = (elapsed x,d)) (more : Plays a (i+1) (hopBack x) l) :
      Plays a i x (d :: l)

theorem Plays.showing (p : Plays a i x ds) : Exhibit a i x := by
  cases p with
  | done h | step h => exact h

theorem Plays.shorten (p : Plays a i x ds) (k : ℕ) : Plays a i x (ds.take k) := by
  induction p generalizing k with
  | done h => simp;exact .done h
  | step h t l _ ih =>
    cases k with
    | zero => simp;exact .done h
    | succ k => rw [List.take_succ_cons];exact .step h t l (ih k)

end

/-! Fetch all arguments from the actual arrays. This includes charging access to the next frame and to the clock output. -/
section
variable {a : Film F}

structure Device (F : Type) [Field F] [DecidableEq F] extends Engine F where
  input : Code F (Film F) (Pocket F)
  action : Code F (FrameArg F) (Pocket F)
  u : ℕ
  feed : ∀ {a z t}, Returns first (firstArgs a) z t →
    ∃ k, Returns input a z k ∧ k ≤ u+t
  fetch : ∀ {b z t}, Returns step (stepArgs b) z t →
    ∃ k, Returns action b z k ∧ k ≤ u+t

theorem precompose {f : X → Y} (p : Code F Y Z) (h : Fixed F f) :
    ∃ (q : Code F X Z) (l : ℕ), ∀ {a z t}, Returns p (f a) z t →
      ∃ k, Returns q a z k ∧ k ≤ l+t := by
  obtain ⟨l,b,v⟩ := h
  refine ⟨.seq b p,l,?_⟩
  intro a z t r
  refine ⟨(b.run a).2+t,?_,Nat.add_le_add_right (v a).2 _⟩
  unfold Returns at *
  simp only [Code.run,(v a).1,r]

theorem device (F : Type) [Field F] [DecidableEq F] : Nonempty (Device F) := by
  obtain ⟨g⟩ := engine F
  obtain ⟨p,A,e⟩ := precompose g.first first_fixed
  obtain ⟨q,B,f⟩ := precompose g.step step_fixed
  refine ⟨g,p,q,A+B,?_,?_⟩
  · intro a z t y
    obtain ⟨k,b,c⟩ := e y
    exact ⟨k,b,by omega⟩
  · intro a z t y
    obtain ⟨k,b,c⟩ := f y
    exact ⟨k,b,by omega⟩

def Device.runAll (c : Device F) : Code F (Film F × ℕ) (Pocket F) :=
  .seq (.pair .id (.seq .fst c.input)) (.loop c.action)

def Denotes (x : Cabinet F) (n : ℕ) (s : Pocket F) :=
  ∀ v : Held.Frame F, (reloaded x n v s).1 = setup x n (logFactor n)

theorem denotes (b : x.1.1.1.1.1.1 = n) (m : z.1 = setup x n (logFactor n)) :
    Denotes x n (saveFour n z) := restore_map b m

end

end

end NR53.Front.Look
