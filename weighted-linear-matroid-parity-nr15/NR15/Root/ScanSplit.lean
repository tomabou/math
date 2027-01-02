import NR15.Root.Select
import NR15.Run.Compile

/-! Build and scan the numerical start row of the designated hub. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}

abbrev Request (F : Type) := Data F × ℕ

def rooted (x : Request F) : Data F :=
  (x.1.1,x.1.2.1,x.1.2.2.1,tab 0 x.1.1.1 (fun j => Front.edge x.1 (x.1.2.1 x.2) j))

def split (x : Request F) := run (steer (rooted x)) x.2

theorem reroot (a : InputOK R x) (i : Fin n) :
    InputOK (R.inputRow (D.B (R.hub (R.ofAxis i)))) (rooted (x,i.val)) := by
  refine ⟨a.length,a.bound,a.hub,a.mat,?_,a.color,?_⟩
  · intro j
    simp only [rooted]
    rw [tab_in _ _ (show j.val < x.1.1 by rw [a.length]; exact j.isLt),a.hub,a.mat]
    rfl
  exact ⟨_,a.color (R.hub (R.ofAxis i))⟩

theorem split_correct [Fintype H] [DecidableEq H] (a : InputOK R x)
    (d : R.ofAxis i ≠ l)
    (n₀ : NeutralFree D.B R.ofAxis R.hub) (q : R.NoInside D.B) :
    Split R (split (x,i.val)) := by
  obtain ⟨E,g,h,_⟩ := ranked_scan (reroot a i)
  exact run_correct (R:=R.inputRow (D.B (R.hub (R.ofAxis i)))) (reroot a i) h (i:=i) (l:=l) rfl d n₀ q

section
variable {ι : Type*} {T : ι → ℝ} {X : Type}
set_option maxHeartbeats 900000

theorem paid_record (f : Bool) (x : ι → MapData F) (b : Budget T)
    (v : ∀ i, ((x i).1.1.1 * (x i).1.1.2:ℕ) ≤ T i) :
    Paid F x (fun i => record (x i) f) T := by
  let n := fun z : MapData F => z.1.1.1 * z.1.1.2
  let k := fun z : MapData F × ℕ => markAt z.1 (pair f z.1.1.1.1 z.2).1
  let t := fun z : MapData F × ℕ =>
    lamp z.1 (pair f z.1.1.1.1 z.2).1 (pair f z.1.1.1.1 z.2).2
  exact (show Fixed F n by unfold n; circuit).bucket
    (show Fixed F k by unfold k; circuit) (show Fixed F t by unfold t; circuit) x b v

theorem paid_pick (x : ι → MapData F × Mem ℕ × Mem ℕ) (b : Budget T)
    (v : ∀ i, ((x i).1.1.1.1:ℝ) ≤ T i) :
    Paid F x (fun i => pick (x i).1 (x i).2) T := by
  let k := fun _ : (MapData F × Mem ℕ × Mem ℕ) × ℕ => 0
  let t := fun z : (MapData F × Mem ℕ × Mem ℕ) × ℕ =>
    decide (rateAt z.1.1 z.2 ≠ 0) && unlit z.1.2 (markAt z.1.1 z.2)
  have w := Fixed.var (F:=F) (X:= MapData F × Mem ℕ × Mem ℕ)
  have r := w.fst.fst.fst.fst.bucket
    (show Fixed F k by unfold k; circuit) (show Fixed F t by unfold t; circuit) x b v
  exact r.seq ((Fixed.var.get (.num 0)).paid _ b)

theorem paid_write (x : ι → MapData F × ℕ × ℕ) (b : Budget T)
    (v : ∀ i, ((x i).1.1.1.1:ℝ) ≤ T i) :
    Paid F x (fun i => write (x i).1 (x i).2.1 (x i).2.2) T := by
  let f := fun z : (MapData F × ℕ × ℕ) × ℕ =>
    if z.1.2.2 = 0 then decide (z.1.1.1.2.1 z.2 = z.1.1.1.2.1 z.1.2.1)
    else decide (markAt z.1.1 z.2 = markAt z.1.1 (z.1.2.2-1))
  exact Fixed.left.fst.fst.fst.payTab (.bit false) (show Fixed F f by unfold f; circuit) x b v

theorem paid_split (x : ι → Request F) (b : Budget T)
    (v : ∀ i, ((x i).1.1.1+1:ℝ)*((x i).1.1.2+1:ℝ) ≤ T i) :
    Paid F x (fun i => split (x i)) T := by
  have m (i) : ((x i).1.1.1:ℝ) ≤ T i := by nlinarith [v i]
  have w (i) : (((x i).1.1.1*(x i).1.1.2:ℕ):ℝ) ≤ T i := by
    rw [Nat.cast_mul]
    nlinarith [v i]
  have e := Fixed.var (F:=F) (X:=Request F)
  have r : Paid F x (fun i => rooted (x i)) T := by
    let f := fun z : Request F × ℕ => Front.edge z.1.1 (z.1.1.2.1 z.1.2) z.2
    have h := (e.paid x b).fst
    exact h.fst.pair (h.snd.fst.pair (h.snd.snd.fst.pair
      (e.fst.fst.fst.payTab (.lit 0) (show Fixed F f by unfold f; circuit) x b m)))
  have a : Paid F x (fun i => steer (rooted (x i))) T :=
    r.pair (r.seq (scan_paid _ b v))
  have d := a.pair (a.seq ((paid_record false _ b w).pair (paid_record true _ b w)))
  have h := d.seq (paid_pick _ b m)
  exact (a.pair ((e.snd.paid x b).pair h)).seq (paid_write _ b m)

end
end NR15.Root.Path
