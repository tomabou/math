import NR15.Descent.Schedule

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Descent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {A : Mem Chain.Strip} {B : Mem Chain.Strip}


open NR53.Wedge NR53.Skew NR53.Skew.Hubs NR53.Repair.Actual.Middle
variable {K : Matrix (Fin n) (Fin n) F}

def initial (x : Source F n) (K : Matrix (Fin n) (Fin n) F) : Bank.Old F n :=
  ⟨currentPin n x.start,evalAt n x.start.1.1.1.2,piles n x.start,K,fun _ => 0,fun _ _ => 0⟩
def beginAt (z : Cabinet F) : Panel F := (Pencil.seed z 0,fun _ => 0,fun _ _ => 0)

structure Input (x : Source F n) (K : Matrix (Fin n) (Fin n) F) : Prop where
  width : (Repair.printed x.start).1.1 = n
  named : Proper n x.start
  forest : ∃ M, Roots x.root (currentPin n x.start) x.color (evalAt n x.start.1.1.1.2)
    (piles n x.start) K M ∧ Uncut.change K M = x.table
  order : Bands.Ordered n x.start
  sums : ∀ i : Fin n, Pile.Sums i.val (x.start.2 i.val)
  live : Separate x.real (currentPin n x.start) (piles n x.start)
  tall : Meter.tall x.scale x.cap (Ridge.deck n x.start)

theorem Input.valid (q : Input x K) (w : Handoff.Marked x.hit m) :
    Valid x m (beginAt x.start) (initial x K) := by
  have e := Pencil.prepared q.width q.named 0
  refine ⟨⟨q.forest,rfl,?_,q.live,?_⟩,
    ⟨⟨e.width,e.side,e.pin,e.price,e.stack⟩,fun _ _ _ => rfl,
      fun _ => rfl,fun _ _ => rfl⟩,w⟩
  · refine ⟨?_,q.sums,fun _ => le_rfl,fun _ => le_rfl,fun _ => le_rfl⟩
    intro i h
    change currentPin n x.start i = i at h
    have v := q.order i
    rw [h] at v
    exact v
  intro i
  exact (Nat.zero_add _).le.trans (q.tall i)

abbrev Opening (F : Type) := SetUp × Cabinet F
def openJob (x : Source F n) (m : Mem Bool) : Opening F := (((x.scale,m),x.cap),x.start)

def openRun : Row (Opening F) (Record F) := fun u => runs (u.1,beginAt u.2)

theorem pay_openRun : Bill F (openRun (F:=F)) := by
  apply Bill.uniform
  intro I a b t e
  have h : Budget t := fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (e i).1
  have v : Fixed F (fun z : Opening F => (z.1,beginAt z.2)) := by
    unfold beginAt Pencil.seed Repair.printed
    circuit
  exact (v.paid a h).seq (pay_runs.paid (fun i => e i))

theorem Input.run (q : Input x K) (w : Handoff.Marked x.hit m) :
    ∃ y₀ B a₀ k t, Valid x m y₀ a₀ ∧ Route x B 0 (initial x K) a₀ k t ∧
      openRun (openJob x m) (y₀,k,B) (expense x) := (q.valid w).run


end NR15.Descent
