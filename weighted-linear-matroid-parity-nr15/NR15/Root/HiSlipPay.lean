import NR15.Root.HiBudget

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} 
  {j c b : ℕ} {δ : ℝ} {v : Body F}
open NR15.Flag.Aux
variable {I : Type*} {l k : ℕ}

open NR15.Flag.Ordered.Bottom.Pass.Harbor
variable {w : Body F} {mp : Courier.Mix F}
  {a : Epoch.Change v.d w.d} {π : Aux.Table F} {Z : ℕ → Fin v.d.n → F}

variable {J : Type} (V W₀ : J → Body F) (A : ∀ i, Epoch.Change (V i).d (W₀ i).d)
  (M : J → Courier.Mix F)
local notation "X₀" => (fun i => Body.code (V i))
local notation "Q₀" => (fun i => Epoch.factor l (total (size (Body.t (V i)))))
local notation "B₀" => (fun i => Epoch.rate δ l (size (Body.t (V i))))

variable (d : 0 ≤ δ) (p : ∀ i, (V i).Valid c)
    (h : ∀ i, Covers (A i) (M i))

include d p h
theorem pay_log : Paid F X₀ (fun i => (A i).log) B₀ := by
  have a : Budget B₀ := fun i => (sized _).ample d _
  have z := (Paid.input (F:=F) (a:=X₀) (T:=B₀)).snd.fst.snd.fst.snd.fst.snd.snd.fst
  have w := z.fst.fst.fst.fst.fst
  have l₀ : ∀ i, ((Digit.width (V i).x):ℝ) ≤ B₀ i := by
    intro i
    rw [← Body.dim]
    exact (Nat.cast_le.mpr (p i).point.dims).trans (total_rate _ d _)
  have k := w.seq (Fixed.var.payTab (.num 0) Fixed.right _ a l₀)
  exact (k.pair ((Fixed.num 4).empty.paid _ a)).congr (fun i => (h i).log.symm)

omit h in
theorem pay_finish (Z : ∀ i, ℕ → Fin (V i).d.n → F)
    (π : J → Aux.Table F)
    (g : ∀ i, Printed b (size (V i).t) (A i) (Z i) (π i)) :
    Paid F (fun i => (X₀ i,((W₀ i).code,(A i).log,M i),π i))
      (fun i => answer (V i).x (W₀ i).x (M i) (π i))
      (fun i => Epoch.rate δ b (size (V i).t)) := by
  have a := Paid.input (F:=F) (a:=fun i => (X₀ i,((W₀ i).code,(A i).log,M i),π i))
    (T:=fun i => Epoch.rate δ b (size (V i).t))
  have z := a.fst.snd.fst.snd.fst.snd.fst.snd.snd.fst.fst.fst.fst.fst
  have w := a.snd.fst.fst.snd.fst.snd.fst.snd.fst.snd.snd.fst
  exact (z.fst.pair (z.snd.pair (a.snd.fst.snd.snd.pair
    (w.fst.fst.fst.snd.snd.snd.pair a.snd.snd)))).seq
      (Courier.pay_amend (fun i => storage_bound (mp:=M i) (p i) (g i) d))

end Glide
end NR15.Root.High
