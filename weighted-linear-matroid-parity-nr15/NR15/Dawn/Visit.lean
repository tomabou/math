import NR15.Dawn.Charge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dawn

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}


def total (p : Job F) (l : List (Cabinet F)) :=
  Tide.price (ready p) p.2 + toll p.2 l + 1

abbrev Landing (F : Type) := Cabinet F × Mem ℕ

def finish (p : Job F) (y : Pack F) : Landing F :=
  (unturn y.1.1 p.1.2.2.1 p.1.2.2.2,y.2)

def Visit : Run.Row (Job F × Mem ℕ) (Landing F) := fun t b c =>
  ∃ (z' : Cabinet F) (l : List (Cabinet F)),
    Tide.Safe (printed (ready t.1)) t.1.2 ∧
    Run.Stopped Step more (((ready t.1,t.1.2),t.2),leftTime (ready t.1))
      ((z',t.1.2),recorded l t.2) ((toll t.1.2 l:ℝ)+1) ∧
    (printed z').1.1 = (printed (ready t.1)).1.1 ∧
    b = finish t.1 ((z',t.1.2),recorded l t.2) ∧ (total t.1 l:ℝ) ≤ c

theorem Foot.side {l : List (Cabinet F)} (h : Foot q f z z' D G l) :
    Tide.Safe (printed z) f ∧ (printed z').1.1 = (printed z).1.1 := by
  induction h with
  | stop s => exact ⟨s.safe,rfl⟩
  | step _ s _ ih => exact ⟨s.safe,ih.2⟩

theorem Foot.visit {s : Job F} {l : List (Cabinet F)} (a : Mem ℕ)
    (h : Foot q s.2 (ready s) z' D G l) :
    Visit (s,a) (finish s ((z',s.2),recorded l a)) (total s l) :=
  ⟨_,_,h.side.1,h.halt a,h.side.2,rfl,le_rfl⟩

theorem pay_visit : Run.Bill F (Visit (F:=F)) := by
  apply Run.Bill.uniform
  intro J a b T v
  choose y l h d w e g using v
  have u : ∀ i, (Tide.price (ready (a i).1) (a i).1.2:ℝ) ≤ T i :=
    fun i => (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans (g i)
  have z (i) : ((printed (ready (a i).1)).1.1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr ((Nat.le_succ _).trans (rate _ _))).trans (u i)
  have x (i) : (toll (a i).1.2 (l i):ℝ)+1 ≤ T i := by
    refine le_trans ?_ (g i)
    unfold total
    push_cast
    exact add_le_add_left (le_add_of_nonneg_left (by positivity)) _
  have t : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (x i)
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have r := ((p.fst.seq (pay_lit h u)).pair p.fst.snd).pair p.snd
  have m := r.seq (pay_follow t (y:=fun i => ((y i,(a i).1.2),recorded (l i) (a i).2))
    (fun i => by obtain ⟨k,v,o,a,b,u⟩ := d i; exact ⟨k,v,o,a,b,u.trans (x i)⟩))
  have b := (m.fst.fst.pair p.fst.fst.snd.snd).seq (unlit t (fun i => by dsimp; rw [w];exact z i))
  exact (b.pair m.snd).congr fun i => (e i).symm


end NR15.Dawn
