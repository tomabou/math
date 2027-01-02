import NR15.Flag.QuayVolume

/-! Gate selection and the entire physical input preparation
share the digit frame. The return value contains only the mixed
rectangle, grades, prices and labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR53 NR53.Phys NR53.Phys.Bands NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run
open NR15.Tier.Wire.Reader (cabinet)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  (d : Market.Desk F) (gate : ℕ)
  {M : Fold.Panel F}


def initial (K : Grid F) := (d.t.record d.x,K,gate)
variable {σ : ℝ} (h : 3/2 ≤ σ)
  (a : ι → Market.Desk F) (G : ι → ℕ) (K : ι → Grid F)
  (v : ∀ i, Window.Stored (dep (a i)) (K i)) (s : ∀ i, Short (a i))

include h v s
theorem mounted_paid :
    Paid F (fun i => (basic (a i),K i))
      (fun i => mounted (a i) (K i)) (fun i => Study.fee σ (a i).t) := by
  have u := fun i => room (a i) h
  have b : Budget (fun i => Study.fee σ (a i).t) := fun i => (u i).budget
  have p := fun i => (profiled (a i) (v i)).sound
  have x := Paid.input (F:=F) (a:=fun i => (basic (a i),K i)) (T:=fun i => Study.fee σ (a i).t)
  have y := ((x.fst.seq (paid_start b)).pair x.snd).pair (x.fst.seq (paid_names b u))
  exact y.seq ((Fold.Wave.pay_mount p (by linarith : 5/4 < σ) K
    (fun i => names (a i))).mono fun i => volume (a i) h (p i) (s i))

theorem prepared :
    Paid F (fun i => initial (a i) (G i) (K i))
      (fun i => call (a i) (G i) (mounted (a i) (K i))) (fun i => Study.fee σ (a i).t) := by
  have u := fun i => room (a i) h
  have b : Budget (fun i => Study.fee σ (a i).t) := fun i => (u i).budget
  have x := Paid.input (F:=F) (a:=fun i => initial (a i) (G i) (K i))
    (T:=fun i => Study.fee σ (a i).t)
  have l : Paid F (fun i => initial (a i) (G i) (K i))
      (fun i => basic (a i)) (fun i => Study.fee σ (a i).t) := x.fst.fst.fst.pair x.fst.snd
  have z := (l.pair x.snd.fst).seq (mounted_paid h a K v s)
  exact (l.pair (z.pair x.snd.snd)).seq (paid_call b u)

include ok
theorem static :
    ∃ (b : ι → Market.Hybrid F) (k : ℕ), (∀ i, Agrees (a i) (G i) (b i)) ∧
    Paid F (fun i => initial (a i) (G i) (K i))
      (fun i => (b i).w) (fun i => (a i).t.bill σ k) := by
  choose b m p using fun i => converted ok (a i) (G i)
    (by norm_num : (0:ℝ) < 1/4) (profiled (a i) (v i))
  obtain ⟨C,j,e⟩ := Summit.global_rate (F:=F) h
  refine ⟨b,j+2,m,?_⟩
  have z := ((Harbor.bill (by norm_num : (0:ℝ) < 1/4) J).paid p).grow C
    (U:=fun i => (a i).t.bill σ (j+2))
    (fun i => (e _ _ _ (widths (a i)).1 (widths (a i)).2).trans
      (mul_le_mul_of_nonneg_left (Digit.rate_mono (a i).t.pos le_rfl (Nat.le_add_right ..))
        (by positivity)))
  exact ((prepared h a G K v s).grow _ (fun i =>
    Study.allowance h (a i).t (Nat.le_add_left 2 j))).seq z

end NR15.Flag.Ordered.Bottom.Pass.Harbor
