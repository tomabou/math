import NR15.Tier.FoldVolume
/-! Read addresses only from the actual rotated digit frame.
Storing and looking up the serial numbers takes linear time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase
open NR53.Phys.Bands
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {y : Cabinet F × Grid F}
  {σ : ℝ} {k : ℕ}

variable {I : Type*} {T : I → Stage F} {X : I → Digit.Frame F}
  (f : I → Mem F) (Y : I → Cabinet F × Grid F)
  (s : 3/2 ≤ σ) (m : 2 ≤ k)

include s in
theorem pay_names :
    Paid F (fun i => source (T i) (X i) (f i)) (fun i => tags (T i) (X i))
      (fun i => fee σ (T i)) := by
  let A := fun i => fee σ (T i)
  let z := fun i => params (T i) (X i) (f i)
  have b : Budget A := fun i => room s (T i)
  have v : ∀ i, (↑(2*(z i).1.2:ℕ):ℝ) ≤ A i :=
    fun i => le_trans (by change (↑(2*(T i).pairs:ℕ):ℝ) ≤ _;unfold span;norm_cast;omega)
      (covers s _)
  have k : Fixed F (fun x : Params F => 2*x.1.2) := by circuit
  have j : Fixed F (fun x : Params F × ℕ => index x.1.2.1 x.2) := by circuit
  have d : Fixed F (fun x : Params F × ℕ => x.2/2) := by circuit
  exact (paid_params b).seq ((paid_request z b v).snd.fst.pair
    (Market.pay_plant (.num 0) k (.bit true) j d z b v))

abbrev received (t : Stage F) (x : Digit.Frame F) (a : Mem F) (y : Cabinet F × Grid F) :=
  (source t x a,y)

include s m in
theorem pay_mounted
    (c : ∀ i, ∃ b : Witness (T i) (X i), b.One (f i))
    (g : ∀ i, Flag.Renew.Fresh (X i) (span (T i)))
    (l : ∀ i, Produced (T i) (X i) (f i) (Y i)) :
    Paid F (fun i => received (T i) (X i) (f i) (Y i))
      (fun i => mounted (T i) (X i) (f i) (Y i)) (fun i => (T i).bill σ k) := by
  choose b h using c
  choose e he using fun i => Witness.Endpoint.register (h i)
  let u := fun i => arrival (T i) (X i) (f i)
  have p : ∀ i, Level.Sound (b i).n (u i) :=
    fun i => (Witness.mounted_ready (h i) (e i) (l i)).sound
  have z := (Fold.Wave.pay_mount p (show 5/4 < σ by linarith)
    (fun i => (Y i).2) (fun i => tags (T i) (X i))).mono
    (U:=fun i => fee σ (T i)) (fun i => Witness.volume_fee (h i) (p i) (g i) s)
  have w := Paid.input (F:=F) (a:=fun i => received (T i) (X i) (f i) (Y i))
    (T:=fun i => fee σ (T i))
  have d := w.snd.congr (f:=fun i => (Uncut.thin (u i),(Y i).2))
    (fun i => Prod.ext (l i).same rfl)
  exact ((d.pair (w.fst.seq (pay_names f s))).seq z).grow _ (fun i => allowance s _ m)

end NR15.Tier.Study
