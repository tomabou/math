import NR53.AxleNumerator
import NR53.AxleReport

/-! An exact next-state card and normalized scalar, for every coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand
variable {hub seen key : Mem ℕ} {win : Mem ℕ × Mem ℕ × Mem ℕ × Mem ℕ}
open Skew Skew.Hubs
variable {U H₀ : Type} [Fintype H₀] [Fintype U] {D : Family F (Fin n) U}
  {R : Hubs D H₀} {E : R.Resolution} {M : Table F H₀ (Fin n)}
  {L : Posted F (Fin n)} {x y : Fin n}
  {z : MapData F} {g : Guide E}
variable {k₀ : H₀}

section
variable {o : Office F} {v : Delayed.Desk F H₀ (Fin n)}

def readNorm (o : Office F) (h i : ℕ) := measure o.1.1.1 i (report o h i)
abbrev Sample (F : Type) := Front.Card F × F

def sample (z : Display F) (o : Office F) (i : ℕ) : Sample F :=
  let b := electedAt z o i
  (b,normalized (readNorm o z.1.2 i) (readNorm o z.1.2 b.1.1) b)

def pointAt (z : MapData F) (i : ℕ) : Sample F :=
  (lookup z.1 z.2 i,z.1.2.2.2 i)

theorem norm_at (p : Implements R o H v) (i : Fin n) :
    readNorm o H i.val = weight (finalDesk o H) i.val := by
  rw [readNorm,report_eq p]
  rfl

theorem sample_eq {z : Display F}
    (p : Implements R o z.1.2 v) (s : Delayed.Closed E v.M v.L v.order)
    (vis : E.Visible) (i : Fin n)
    (h : Aligned v.L z.1.1 d (Union.find z.2.1 z.1.2))
    (q : z.2.2 = answers z.1.1 d (Union.find z.2.1 z.1.2)
      o.1.1.1.2.1 (seenRow (finalDesk o z.1.2))) :
    sample z o i.val = pointAt (reselect (finalDesk o z.1.2)) i.val := by
  let a := p.shows s vis
  let y := a.show_new p.writes.data
  let r := (a.picked p.writes.data).point i
  let u := reselect (finalDesk o z.1.2)
  have k : (lookup u.1 u.2 i.val).1.1 = r.val := y.pin i
  have e : readNorm o z.1.2 (lookup u.1 u.2 i.val).1.1 =
      weight (finalDesk o z.1.2) (lookup u.1 u.2 i.val).1.1 := by
    rw [k,norm_at p]
  dsimp only [sample,pointAt]
  rw [aligned_elected p s vis i h q,norm_at p,e]
  exact Prod.ext rfl (normalized_eq a p.writes.data i)

end

/-! The returned normalized scalar yields the subtraction coefficient without a second query. -/
def scalar (i : ℕ) (u : Sample F) :=
  if u.1.1.2.2 then if i = u.1.1.1 then 0 else u.2 else 0

theorem fixed_scalar {i : X → ℕ} {u : X → Sample F} (j : Fixed F i) (v : Fixed F u) :
    Fixed F (fun x => scalar (i x) (u x)) :=
  v.fst.fst.snd.snd.branch (Fixed.by_test (j.eq v.fst.fst.fst) (.lit 0) v.snd) (.lit 0)

theorem scalar_eq (r : Shows z g) (w : InputOK R z.1) (i : Fin n) :
    scalar i.val (pointAt (reselect z) i.val) = factorAt (reselect z) i.val := by
  classical
  let h := r.show_new w
  change (if wideAt (reselect z) i.val then if i.val = markAt (reselect z) i.val then 0
    else tab 0 z.1.1.1 (chosenNorm z (votes z)) i.val else 0) = _
  rw [h.pin,h.value,tab_in _ _ (i.isLt.trans_eq w.length.symm)]
  by_cases t : E.full (R.ofAxis i)
  · rw [ite_eq_left ((h.full i).mpr t),r.chosen_value w i t]
    simp only [Guide.coeff,t,Guide.point,Shows.picked,↓reduceIte,Fin.val_inj,true_and]
    split_ifs <;> first | rfl | contradiction
  rw [ite_eq_right (mt (h.full i).mp t),Guide.coeff,ite_eq_right (fun q => t q.1)]

theorem read_scalar {b : Front.Data F} (w : InputOK R b) (i : Fin n) :
    scalar i.val (pointAt (guided b) i.val) = factorAt (guided b) i.val := by
  obtain ⟨E,g,r,_⟩ := ranked_scan w
  exact scalar_eq r w i

end NR53.Reserve.Strand
