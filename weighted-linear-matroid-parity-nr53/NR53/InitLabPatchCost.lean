import NR53.InitLabPatch
import NR53.FlowEditRead

/-! A repair reads the indicated new priorities and touches only paths dictated by the given addresses. Duplicate addresses are harmless and are charged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial
open Finset Skew Skew.Hubs Wedge Classical Phys Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {n m k i j t : ℕ}
  {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x old : Cabinet F}
  {P : H → FamilyOut F (Fin n)} {w : Look R x P}
  {v : Look w.peel.hubs (hopBack x) w.peel.parts}
  {u u' pins : Mem ℕ} {a b : Fin n}
open Reserve Reserve.Strand OrderTree
open Phys.Uncut.Timeline.Track
variable {z : Calendar} {A A' : PriceIndex} {d roots : Ids}
  {I : Type*} {T : I → ℝ} {r : I → X}

theorem paid_repair {N : I → ℕ} {B : I → PriorityTree.Board} {D : I → Ids} {E : I → EntryMap}
    (h : Budget T) (l : ∀ i, ((D i).1:ℝ) ≤ T i)
    (b : ∀ i, (((D i).1+1)*logFactor (N i):ℕ) ≤ T i)
    (n : Paid F r N T) (y : Paid F r B T) (d : Paid F r D T) (e : Paid F r E T) :
    Paid F r (fun i => repair (N i) (B i) (D i) (E i)) T := by
  have q := Fixed.var (F:=F) (X:=(EntryMap × Ids) × ℕ)
  have v := (e.pair d).seq (Select.pay_contents
    (ψ:=fun x : EntryMap × Ids => priorities x.1) (.num 0)
    ((q.fst.fst.get q.snd).fst) h l Paid.input.snd)
  let x := fun i => ((N i,B i),shortDates (D i) (priorities (E i)))
  have u : Paid F r x T := (n.pair y).pair (d.pair v)
  exact u.seq (((repair_dates_paid F).pull x).mono b)

theorem paid_change {N t : I → ℕ} {Z : I → Calendar} {D : I → Ids} {G : I → ℕ → EntryValue}
    (h : Budget T) (l : ∀ i, ((D i).1:ℝ) ≤ T i)
    (b : ∀ i, (((D i).1+1)*logFactor (N i):ℕ) ≤ T i)
    (n : Paid F r N T) (v : Paid F r t T) (z : Paid F r Z T) (d : Paid F r D T)
    (g : Paid F (fun j : I × ℕ => (r j.1,j.2)) (fun j => G j.1 j.2) (fun _ => 1)) :
    Paid F r (fun i => change (N i) (t i) (Z i) (D i) (G i)) T := by
  have e (i) : ((D i).1:ℝ)*1 ≤ T i := by rw [mul_one];exact l i
  have p := paid_overWrite (u:=fun i j => (G i j).1)
    z.snd.fst d h (U:=fun _ => 1) (fun _ => le_rfl) e g.fst
  have a := paid_overWrite (u:=fun i j => (G i j).2)
    z.fst.snd d h (U:=fun _ => 1) (fun _ => le_rfl) e g.snd
  exact (v.pair a).pair (p.pair (paid_repair h l b n z.snd.snd d p))

end NR53.Front.Look.ScanEnv.Initial
