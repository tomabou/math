import NR53.SparsePressPlaced
import NR53.SpotTapeCost

/-! Cleaning reads only the root block and the table. The dimension of the record sequence plays no role. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}
open Postorder.Split
variable {ι : Type*} {δ : ℝ} {Y₀ : Sheet F}
open Pages.Compressed Phys.Reader.Collect.Balance

def muteCost (y : Package F) := ((y.1.rows:ℝ)+1)*(y.1.width+1:ℝ)

theorem muteBounds (y : Package F) :
    1 ≤ muteCost y ∧ (y.1.rows:ℝ) ≤ muteCost y ∧ (y.1.width:ℝ) ≤ muteCost y ∧
    (y.1.rows:ℝ)*y.1.width ≤ muteCost y := by
  have a : (y.1.width:ℝ)+1 ≤ muteCost y := le_mul_of_one_le_left (by positivity) (by simp)
  have b : (y.1.rows:ℝ)+1 ≤ muteCost y := le_mul_of_one_le_right (by positivity) (by simp)
  refine ⟨le_trans (by simp) a,by linarith,by linarith,?_⟩
  unfold muteCost
  gcongr <;> linarith

theorem paid_mute (v : ι → Package F) :
    Paid F v (fun i => clean (v i)) (muteCost ∘ v) := by
  have h : Budget (muteCost ∘ v) := fun i => (muteBounds _).1
  have z := Fixed.var (F:=F) (X:=Package F)
  have t := z.fst.fst.fst
  have n := t.snd.fst.fst.fst
  have a := Fixed.var (F:=F) (X:=(Package F × ℕ) × ℕ)
  have c := a.fst.fst.snd.snd
  have i := a.fst.snd
  have j := a.snd
  have b := a.fst.fst.fst.fst
  have w := b.fst.snd.fst
  have g := ((w.fst.snd.snd.get i).get j)
  have g' := ((b.snd.get b.fst.snd.snd.fst).get i).get j
  have u := (c.get i).isZero
  have r := (c.get j).isZero
  have f := u.by_test (r.by_test g (.lit 0)) (.lit 0)
  have f' := u.by_test (r.by_test g' (.lit 0)) (.lit 0)
  have m := t.fst.payRect n f v h (fun _ => (muteBounds _).2)
  have m' := t.fst.payRect n f' v h (fun _ => (muteBounds _).2)
  have y := Fixed.var (F:=F) (X:=Package F × ℕ)
  have e := (y.fst.snd.snd.get y.snd).isZero.by_test (y.fst.fst.fst.fst.snd.fst.snd.get y.snd) (.int 0)
  have p := n.payTab (.int 0) e v h (fun _ => (muteBounds _).2.2.1)
  have table := (n.paid v h).pair ((t.snd.fst.fst.snd.fst.paid v h).pair m)
  have file := (t.fst.paid v h).pair ((table.pair p).pair (t.snd.snd.paid v h))
  have write := ((z.fst.fst.snd.pair t.snd.snd.fst).paid v h).pair m'
  have aux := Fixed.var (F:=F) (X:=(Mem (Grid F) × ℕ) × Grid F)
  have x := write.seq ((aux.fst.fst.put aux.fst.snd aux.snd).paid _ h)
  exact ((file.pair x).pair (z.fst.snd.paid v h)).pair (z.snd.paid v h)

/-! The complete restriction and contact reconstruction, including the full translated tape, without the product of width and number of records. -/
section
open Contacts.Remap Contacts.Remap.Runs.Short
variable {σ : ℝ}

abbrev Labeled (F : Type) := Copy F × Table × Mem ℕ

def reconstruction (σ : ℝ) (x : Shrink F) (d : Table) :=
  Runs.Short.cost σ x d + stripeTime x d

theorem room_reconstruct {σ : ℝ} (h : 2 ≤ σ) (x : Shrink F) (d : Table) :
    let T := reconstruction σ x d
    Runs.Short.cost σ x d ≤ T ∧ tapeTime x d ≤ T ∧ trimTime x d ≤ T ∧ 1 ≤ T := by
  have p := (trim_bound x d).trans (Runs.area_bill _ h)
  have m : 1 ≤ trimTime x d := (Shrink.sizes _).1
  have a : Runs.Short.cost σ x d ≤ reconstruction σ x d :=
    le_add_of_nonneg_right (zero_le_one.trans (stripe_pos ..))
  have r : trimTime x d ≤ reconstruction σ x d :=
    (le_add_of_nonneg_of_le (zero_le_one.trans (grid_pos ..)) p).trans a
  exact ⟨a,add_le_add (le_add_of_nonneg_right (zero_le_one.trans (m.trans p))) le_rfl,r,m.trans r⟩

theorem mute_room (u : Copy F) (d : Table) :
    muteCost (packRuns u d) ≤ trimTime u.1 d := by
  change ((u.1.rows:ℝ)+1)*(u.1.width+1:ℝ) ≤
    ((u.1.rows:ℝ)+d.1+1)*(u.1.width+1:ℝ)
  gcongr
  exact le_add_of_nonneg_right (by positivity)

theorem paid_joint (P : ProductSpec F σ (fun n b => b ≤ n)) (h : 2 < σ)
    (v : ι → Labeled F) (g : ∀ i, Runs.Short.Sound (v i).1.1 (v i).2.1 (v i).2.2) :
    Paid F v (fun i => refolded (v i).1 (v i).2.1)
      (fun i => reconstruction σ (v i).1.1 (v i).2.1) := by
  let T := fun i => reconstruction σ (v i).1.1 (v i).2.1
  let X : ι → Issue F := fun i => ((v i).1.1,(v i).2)
  have l := fun i => room_reconstruct h.le (v i).1.1 (v i).2.1
  have e := Paid.input (F:=F) (a:=v) (T:=T)
  have y : Paid F v X T := e.fst.fst.pair e.snd
  have t := y.seq ((pay_tape X g).mono (fun i => (l i).2.1))
  have p := y.seq ((pay_blocks P h X g).mono (fun i => (l i).1))
  have c := y.seq (((trim_pay X).seq (Shrink.pay_table _)).mono (fun i => (l i).2.2.1))
  have w := (((y.fst.fst.fst.snd.pair (c.pair t)).pair p).pair e.fst.snd.fst.snd.fst).pair e.fst.snd
  exact w.seq ((paid_mute (fun i => packRuns (v i).1 (v i).2.1)).mono
    (fun i => (mute_room _ _).trans (l i).2.2.1))

end

end NR53.Branched.Restart
