import NR15.Tier.QxLaunch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

open Book.Double
variable {u : Supply F} {live : Mem Bool} {δ : ℝ} {solve : Book.Solver F} {k : ℕ}

open NR15.Tier.Track NR15.Height

open Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {M : Mem (Front.Pile F)} {D : ℕ} {J : Type*} {T : J → ℝ}
open Segments


theorem paid_trial (a : J → Job F) (e : 0 < δ)
    (w : ∀ j, Accepted δ solve k (a j) (T j)) :
    Paid F a (fun j => trial solve (a j)) T := by
  choose D h b using (fun j => (w j).pre)
  choose z c m n t using (fun j => (w j).proper)
  have e₀ : 2 < 9/4+δ := by linarith
  have u : Budget T := fun i => (batch_one ..).trans (b i)
  have vol (j) : (((z j).N+1:ℝ)*((z j).m+1:ℝ)) ≤ T j := by
    apply le_trans _ (t j)
    exact_mod_cast tower e₀ _ _ _
  have axes (j) : ((a j).1.1.1.1:ℝ) ≤ T j :=
    (Nat.cast_le.mpr (n j)).trans ((le_add_of_nonneg_right zero_le_one).trans
      ((funded e₀ ..).trans (t j)))
  have lit (j) : ((frame (a j)).2.2.1:ℝ) ≤ (z j).m+1 := by
    change (((enumerate (a j).1.1.2.1 (a j).1.1.1.1).1):ℝ) ≤ _
    rw [shade_count]
    exact (Nat.cast_le.mpr (m j)).trans (le_add_of_nonneg_right zero_le_one)
  have bill (j) : ((frame (a j)).2.2.1:ℝ) ≤ T j := (lit j).trans
    ((le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
      (vol j))
  have link (j) : ((frame (a j)).2.2.1:ℝ)*(frame (a j)).num ≤ T j := by
    rw [mul_comm]
    exact (mul_le_mul ((Nat.cast_le.mpr (n j)).trans (le_add_of_nonneg_right zero_le_one))
      (lit j) (by positivity) (by positivity)).trans (vol j)
  let x := fun j => (a j).1
  have r := (paid_make x D (fun j => (w j).bands) h).mono b
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have y := Fixed.var (F:=F) (X:=Job F)
  have v := Fixed.var (F:=F) (X:=Job F × ℕ)
  have num := y.fst.fst.fst.fst.enumerate (v.fst.fst.fst.snd.fst.get v.snd) a u axes
  have frame₀ : Paid F a (fun j => frame (a j)) T :=
    (p.fst.fst.pair p.snd).pair ((p.fst.seq r).pair num)
  have count := p.fst.fst.seq ((Segments.paid (fun i => (a i).1.1)).mono
    fun i => (Segments.rows (a i).1.1 (D i)).trans (b i))
  have fixed : Fixed F (fun q : Packing.Launch F × ℕ × ℕ => revise q.1 q.2.1 q.2.2) := by
    wireStep
  have launch := frame₀.seq (Stock.paid_launch _ u axes bill link)
  have paid₀ : Paid F a (fun j => ready (a j)) T :=
    (launch.pair (num.fst.pair count.fst)).seq (fixed.paid _ u)
  exact paid₀.seq ((Packing.Launch.paid_of _ solve e₀ z c).mono t)

end NR53.Recovery.Mid.Fir.Fast
