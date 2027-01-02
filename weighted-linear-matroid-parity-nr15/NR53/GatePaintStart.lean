import NR53.GatePaintDuo
import NR53.PaidWhile
import NR53.AlarmSweepCost
import NR53.ReserveAdmitCost

/-! The test reads only the scalar velocity associated with the old axis. Tree writes are charged by depth. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset PriorityTree
variable {H n j a k r b i : ℕ} {S : Finset ℕ}
  {A B K : Finset (Fin n)} {t : Book} {ρ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {M : Board} {q : Reserve.Index}
variable {p₁ : X → Printer F} {i₁ j₁ k₁ : X → ℕ} {m₁ : X → Board}
  {u₁ : X × ℕ → ℕ × ℕ} {x : I → X} {T : I → ℝ} {o₁ : X → Ids} {d₁ : X → Alarm.Record}

theorem fixed_wanted (p : Fixed F p₁) (a : Fixed F i₁) :
    Fixed F (fun x => wanted (p₁ x) (i₁ x)) :=
  (((Fixed.num 0).lt a).both (p.snd.snd.snd.fst.lt a).neg).both
    (Reserve.fixed_oldAt p.snd.fst (a.dec (.num 1)))

theorem paid_paint (p : Fixed F p₁) (m : Fixed F m₁) (a : Fixed F i₁) (x : I → X) :
    Paid F x (fun i => paint (p₁ (x i)) (m₁ (x i)) (i₁ (x i)))
      (fun i => (access (p₁ (x i)).1.1:ℝ)) := by
  have b := access_budget (fun i => (p₁ (x i)).1.1)
  exact Paid.ifTrue b ((fixed_wanted p a).paid x b)
    (paid_mark p.fst.fst p.fst.snd m (a.dec (.num 1)) x) (m.paid x b)

theorem paid_duo (p : Fixed F p₁) (m : Fixed F m₁) (a : Fixed F i₁) (c : Fixed F j₁)
    (x : I → X) :
    Paid F x (fun i => duo (p₁ (x i)) (m₁ (x i)) (i₁ (x i),j₁ (x i)))
      (fun i => (access (p₁ (x i)).1.1:ℝ)) := by
  have v := Fixed.var (X:=X × Board) (F:=F)
  exact (Paid.input.pair (paid_paint p m a x)).seq
    (paid_paint (v.fst.seq p) v.snd (v.fst.seq c) _)

/-! Total update time grows with the number of records read and the height of the order tree. -/
def paintCost (x : Printer F) (n : ℕ) := (n+1)*access x.1.1

theorem paint_budget (x : I → Printer F) (n : I → ℕ) :
    Budget (fun i => (paintCost (x i) (n i):ℝ)) := by
  intro i
  change (1:ℝ) ≤ (paintCost (x i) (n i):ℝ)
  have h : 1 ≤ paintCost (x i) (n i) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  exact_mod_cast h

theorem paid_batch (p : Fixed F p₁) (m : Fixed F m₁) (u : Fixed F u₁) (a : Fixed F i₁)
    (x : I → X) :
    Paid F x (fun i => batch (p₁ (x i)) (m₁ (x i)) (fun j => u₁ (x i,j)) (i₁ (x i)))
      (fun i => (paintCost (p₁ (x i)) (i₁ (x i)):ℝ)) := by
  have b := paint_budget (fun i => p₁ (x i)) (fun i => i₁ (x i))
  have h := access_budget (fun i => (p₁ (x i)).1.1)
  unfold batch
  refine Alarm.simple_scan (fun i => m₁ (x i))
    (fun i j M => duo (p₁ (x i)) M (u₁ (x i,j))) b h ?_ (a.paid x b) (m.paid x b) ?_
  · intro i
    rw [paintCost,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)
  have v := Fixed.var (X:=(X × ℕ) × Board) (F:=F)
  have r := v.fst.seq u
  exact paid_duo (v.fst.fst.seq p) v.snd r.fst r.snd _

/-! The inputs are a list of disappearing pivots and the numerical clock reply. New registrations use the same two-sided update. -/
theorem paid_openings (p : Fixed F p₁) (o : Fixed F o₁) (x : I → X) :
    Paid F x (fun i => openings (p₁ (x i)) (o₁ (x i)))
      (fun i => (paintCost (p₁ (x i)) (o₁ (x i)).1:ℝ)) := by
  have v := Fixed.var (X:=X × ℕ) (F:=F)
  have r := (v.fst.seq o).snd.get v.snd
  exact paid_batch p fixed_clear ((r.inc (.num 1)).pair (.num 0)) o.fst x

theorem paid_beginAt (p : Fixed F p₁) (m : Fixed F m₁) (d : Fixed F d₁) (x : I → X) :
    Paid F x (fun i => beginAt (p₁ (x i)) (m₁ (x i)) (d₁ (x i)))
      (fun i => (paintCost (p₁ (x i)) (d₁ (x i)).1:ℝ)) := by
  have v := Fixed.var (X:=X × ℕ) (F:=F)
  have r := (v.fst.seq d).snd.get v.snd
  have b := Alarm.fixed_row r
  have f := (b.eq (v.fst.seq p).snd.snd.fst).by_test (.num 0) (b.inc (.num 1))
  exact paid_batch p m (f.pair ((Alarm.fixed_col r).inc (.num 1))) d.fst x

theorem paid_extendAt (p : Fixed F p₁) (m : Fixed F m₁) (a : Fixed F i₁) (x : I → X) :
    Paid F x (fun i => extendAt (p₁ (x i)) (m₁ (x i)) (i₁ (x i)))
      (fun i => (paintCost (p₁ (x i)) (Reserve.count (p₁ (x i)).2.2.1
        (p₁ (x i)).2.2.2.1 (i₁ (x i))):ℝ)) := by
  have v := Fixed.var (X:=X × ℕ) (F:=F)
  exact paid_batch p m (((v.fst.seq a).inc (.num 1)).pair v.snd)
    (Reserve.fixed_count p.snd.snd.fst p.snd.snd.snd.fst a) x

/-! Create the reservation index and all marks in one program from the two streams. -/
section
variable {q₁ : X → Reserve.Index}

abbrev Marks := Reserve.Index × Board
abbrev Onset (F : Type) := Printer F × Ids × Alarm.Record
abbrev Extra (F : Type) := Printer F × Marks × ℕ

def firstMarks (z : Onset F) : Marks :=
  (Reserve.seed z.1.2.2.1 z.2.2,beginAt z.1 (openings z.1 z.2.1) z.2.2)

def startCost (z : Onset F) := paintCost z.1 (z.2.1.1 + z.2.2.1)

set_option maxHeartbeats 800000 in
theorem paid_firstMarks (F : Type) [Field F] [DecidableEq F] :
    Paid F id (firstMarks (F:=F)) (fun z => (startCost z:ℝ)) := by
  have v := Fixed.var (F:=F) (X:=Onset F)
  have b : Budget (fun z : Onset F => (startCost z:ℝ)) :=
    paint_budget (fun z : Onset F => z.1) (fun z => z.2.1.1 + z.2.2.1)
  have p := Reserve.paid_seed (x:=id) v.fst.snd.snd.fst v.snd.snd b (fun z =>
    Nat.cast_le.mpr ((show z.2.2.1 ≤ z.2.1.1 + z.2.2.1 + 1 by omega).trans
      (Nat.le_mul_of_pos_right _ (show 0 < access z.1.1.1 by unfold access;omega))))
  have u := (paid_openings v.fst v.snd.fst id).mono (U:=fun z => (startCost z:ℝ))
    (fun z => Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_add_right ..))))
  have r := Fixed.var (F:=F) (X:=Onset F × Board)
  have h := paid_beginAt r.fst.fst r.snd r.fst.snd.snd
    (fun z : Onset F => (z,openings z.1 z.2.1))
  exact p.pair ((Paid.input.pair u).seq (h.mono (fun z =>
    Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_add_left ..))))))

end

end NR53.OrderTree.Log
