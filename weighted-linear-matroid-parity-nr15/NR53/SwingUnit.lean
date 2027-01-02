import NR53.LadderLaneRule
import NR53.LadderVisitTotal

/-! Compose the priority pass, ranked execution and parent carry by tuple projections. The intermediate cursor is computed only once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}

abbrev SwingInput (F : Type) := LaneInput F × Alarm.Record × RankMap × Mem ℕ

def unpackRank (a : SwingInput F) (j : Instructions F) : RankInput F :=
  (a.1.1,a.1.2.1,a.2.1,a.2.2.1.2.2.1,j.1,j.2.1,a.2.2.2,j.2.2)

def unpackCarry (a : SwingInput F) (j : Instructions F) (f : Cursor F) : CarryInput F :=
  (a.1.2.1,a.1.1.2.2.2,j.1,f)

def rankWires (F : Type) :
    Code F (SwingInput F × Instructions F) (RankInput F) :=
  let c : Code F (SwingInput F × Instructions F) (LaneInput F) := .seq .fst .fst
  let z : Code F (SwingInput F × Instructions F) (Alarm.Record × RankMap × Mem ℕ) :=
    .seq .fst .snd
  let y := z.seq .snd
  let h := (((y.seq .fst).seq .snd).seq .snd).seq .fst
  .pair (c.seq .fst) (.pair ((c.seq .snd).seq .fst) (.pair (z.seq .fst)
    (.pair h (.pair (.seq .snd .fst) (.pair (.seq .snd (.seq .snd .fst))
      (.pair (y.seq .snd) (.seq .snd (.seq .snd .snd))))))))

def carryWires (F : Type) :
    Code F ((SwingInput F × Instructions F) × Cursor F) (CarryInput F) :=
  let c : Code F ((SwingInput F × Instructions F) × Cursor F) (LaneInput F) :=
    .seq .fst (.seq .fst .fst)
  .pair ((c.seq .snd).seq .fst)
    (.pair ((((c.seq .fst).seq .snd).seq .snd).seq .snd)
      (.pair (.seq .fst (.seq .snd .fst)) .snd))

def swing (p : Code F (LaneInput F) (Instructions F))
    (q : Code F (RankInput F) (Cursor F)) (r : Code F (CarryInput F) (Carried F)) :
    Code F (SwingInput F) (Carried F) :=
  .seq (.pair .id (.seq .fst p))
    (.seq (.pair .id (.seq (rankWires F) q)) (.seq (carryWires F) r))

theorem swing_run {p : Code F (LaneInput F) (Instructions F)}
    {q : Code F (RankInput F) (Cursor F)} {r : Code F (CarryInput F) (Carried F)}
    {a : SwingInput F} {y : Instructions F} {v : Cursor F} {z : Carried F} {k : ℕ}
    (h : Returns p a.1 y i) (g : Returns q (unpackRank a y) v j)
    (b : Returns r (unpackCarry a y v) z k) :
    Returns (swing p q r) a z (i+(j+k)) := by
  have l : (rankWires F).run (a,y) = (unpackRank a y,0) := rfl
  have t : (carryWires F).run ((a,y),v) = (unpackCarry a y v,0) := rfl
  unfold Returns at *
  simp only [swing,Code.run,h,l,g,t,b,zero_add]

/-! One fixed choice of the three programs and their constants is sufficient at every time and dimension. -/
section
open Skew Skew.Hubs Wedge

structure UnitScan (F : Type) [Field F] [DecidableEq F] where
  lane : Code F (LaneInput F) (Instructions F)
  ranked : Code F (RankInput F) (Cursor F)
  transfer : Code F (CarryInput F) (Carried F)
  A : ℕ
  B : ℕ
  C : ℕ
  first : ∀ a : LaneInput F, ∃! y : Instructions F × ℕ,
    Returns lane a y.1 y.2 ∧ y.1 = instructions a ∧ y.2 ≤ A*(a.1.2.2.1+1)
  second : ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} (w : Look R x P)
      {π : Alarm.Plan} {d : Alarm.Record}, Output π x d →
      ∀ {ρ : Fin n → ℕ} {Z : Fin n → Finset w.peel.Free} {r p base : Mem ℕ}
        {Y : Mem Bool} {old : Mem ℕ} {S : Shifts F},
        w.PreparedAt ρ Z r p base Y old S → ∀ (V : w.afterHubs.Resolution),
        ∃ u v f b k t a cost, w.Computed ranked B d ρ Z r p Y old S V u v f b k t a cost
  third : ∀ a : CarryInput F, ∃! y : Carried F × ℕ, Returns transfer a y.1 y.2 ∧
    y.1 = carryNext a ∧ y.2 ≤ C * carryBill a

theorem unit_scan (F : Type) [Field F] [DecidableEq F] : Nonempty (UnitScan F) := by
  obtain ⟨p,A,m⟩ := instructions_program F
  obtain ⟨q,B,s⟩ := ranked_machine F
  obtain ⟨r,C,t⟩ := carry_program F
  refine ⟨p,q,r,A,B,C,m,?_,t⟩
  intro n U H inst D R x P w π d e ρ Z r p base Y old S j V
  obtain ⟨u,v,f,b,k,t,a,c,h,_⟩ := s w e j V
  exact ⟨u,v,f,b,k,t,a,c,h⟩

def UnitScan.step (g : UnitScan F) := swing g.lane g.ranked g.transfer

def stepFee (g : UnitScan F) (n z : ℕ) :=
  (g.A+3*g.C)*((n+1)*(logFactor n+1)+z)

end

end NR53.Front.Look
