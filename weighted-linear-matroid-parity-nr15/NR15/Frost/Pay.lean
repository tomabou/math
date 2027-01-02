import NR15.Frost.Tick

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}
variable {T : ι → ℝ} {f₀ : ι → Mem Bool} {c₀ c₁ : Cache F} {t₀ : ℝ}

open NR15.Run

theorem pay_step : Run.Bill F (Step (F:=F)) := by
  apply Run.Bill.uniform
  intro J a b T h
  choose z g using fun i => (h i).2
  have o := fun i => (g i).room
  have u : Budget T := fun i => (o i).2.2.2.2
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have j := x.fst.fst.seq (Tide.climb (fun i => (a i).1.1.1)
    (fun i => (g i).validate.pair.valid (g i).valid)
    (fun i => (g i).validate.pair.climb_price (g i).valid (o i).1))
  have p : Paid F a (fun i => aim (a i)) T := j.pair x.snd
  have q := p.seq ((pay_renew _).mono (fun i => (o i).2.2.1))
  have f := fun i => (g i).validate.next (g i).proper (g i).safe (o i).2.1
  have w : Paid F a (fun i => renewed (aim (a i))) T := j.pair (x.snd.fst.pair q.snd)
  have k := (w.pair x.fst.fst.snd).seq
    (pay_copy _ (fun i => (f i).2.1) (fun i => (f i).2.2))
  have r := Fixed.var (F:=F) (X:=Pack F)
  have s := Fixed.var (F:=F) (X:=Pack F × ℕ)
  have m := r.fst.fst.fst.fst.fst.fst.fst.fst.fst.payTab (Fixed.num 0)
    (Run.smaller (s.fst.fst.snd.get s.snd) (s.fst.fst.fst.fst.snd.get s.snd).snd.fst) a u
    (fun i => (o i).2.2.2.1)
  exact (((k.pair x.fst.fst.snd).pair m).pair q).congr fun i => (h i).1.symm

theorem fixed_go : Fixed F (go (F:=F)) :=
  Fixed.left.seq Dawn.fixed_more

def Completed : Row (Pack F) (Pack F) := fun a b t =>
  Run.Stopped Step go (a,leftTime a.1.1.1) b t

theorem pay_done : Bill F (Completed (F:=F)) := by
  apply Bill.uniform
  intro I a b t e
  have g (i) : (1:ℝ) ≤ t i := by
    obtain ⟨_,_,w,_,_,l⟩ := e i
    have y := w.sum (fun z => (Step.ready z).2)
    exact le_trans (le_add_of_nonneg_left ((Nat.cast_nonneg _).trans y)) l
  have k : Fixed F (fun a : Pack F => (a,leftTime a.1.1.1)) := by unfold leftTime;circuit
  exact (k.paid a g).seq ((pay_step.stop fixed_go Step.ready).paid e)


end NR15.Frost
