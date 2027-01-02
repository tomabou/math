import NR15.Return.Fit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Branched.Restitch NR53.Skew
open NR53.Postorder NR53.Postorder.Split NR53.Wedge.Spin.Crop
variable {f g : Refill.File F} {a : Fin m ↪ Fin n} {i j₀ : Fin m}
  {c : Upper (Fin n)} {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {G K : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ : Replace.Packet F}
  {Z : Set (Fin n)} {z : Shelf F}

open NR53.Front NR53.Phys.Uncut NR53.Contacts.Remap.Runs.Short

def joint (v : Labeled F) := refolded v.1 v.2.1
def skim (v : Labeled F) : Surface F := (skin (convert (joint v)).1,(convert (joint v)).2)

set_option maxHeartbeats 1300000 in
theorem paid_skim (p : 0 < δ) (v : I → Labeled F) (q : ∀ i, Fit (v i)) :
    Paced F v (fun i => skim (v i))
      (fun i => reconstruction (9/4+δ) (v i).1.1 (v i).2.1)
      (fun i => logFactor (v i).2.1.1) := by
  let T := fun i => reconstruction (9/4+δ) (v i).1.1 (v i).2.1
  let K₀ := fun i => logFactor (v i).2.1.1
  let A := fun i => (v i,joint (v i))
  have r := fun i => room_reconstruct (by linarith : (2:ℝ) ≤ 9/4+δ) (v i).1.1 (v i).2.1
  have b : Budget T := fun i => (r i).2.2.2
  have g := fun i => Fast.source (y:=(v i).1) (q i)
  have h := fun i => (Fast.time_le (v i)).trans ((tape_room _ _).2.1.trans (r i).2.1)
  have e := fun i => (Fast.time_room (Fast.parts (A i))).2.1.trans (h i)
  have y := paid_joint (square_product F δ p) (by linarith) v q
  have z := (Paid.input.pair y).seq ((Fast.paid_ready v).mono (fun i => (r i).2.1))
  have j := Fast.paid_headers (fun i => Fast.ready (A i)) (T:=T) b
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (e i))
  have u : Paid F v (fun i => ((joint (v i)).1.heads,(joint (v i)).1.fees)) T :=
    (z.seq j).congr (fun i => Prod.ext (g i).heads_eq (g i).fees_eq)
  have k := (z.paced K₀).seq ((Fast.Frozen.thin_towers
    (fun i => Fast.parts (A i)) g).mono h)
  have f := y.thenFixed fix_boardTail b
  have m := f.fst.pair (u.fst.pair (f.snd.pair y.snd.snd))
  have w := Fixed.var (F:=F) (X:=Front.Data F)
  have d := (((m.thenFixed (Fast.Frozen.fixed_thin w) b).pair u.snd).pair y.snd.fst.snd.snd).paced K₀
  exact (d.pair k).pair ((y.fst.fst.fst.snd.fst.pair y.snd.fst).paced K₀)


end NR15.Port
