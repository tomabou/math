import NR15.Tier.ArLaunch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}


/-- A complete compressed forward or inverse product on the two thin
views, including the reduction to single-level pivot runs. -/
theorem paid (δ₀ : 0 < δ)
    (u : ∀ i, Permit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (Q₀ i) (f i) (a i) (p i) (g i))
    (e : ι → Bool) (X : ι → Grid F × Grid F) :
    Paid F (fun i => ((((n₀ i,d₀ i),h₀ i),((f i,a i,p i),g i)),(e i,X i)))
      (fun i => response (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i) (e i) (X i))
      (fun i => price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let T := fun i => price δ (N₀ i) (h₀ i) (Q₀ i)
  let W := fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)
  let l := fun i => logFactor (n₀ i)+1
  let c := fun i => pack (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i)
  let z₀ := fun i => (c i,e i,X i)
  let z := fun i => ((l i,c i,e i),X i)
  let r := fun i t => Height.pos (e i) (l i) t
  let state := fun i => scan (X i) fun t =>
    act (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i) (e i) (r i t)
  have w : Budget W := fun i => (u i).budget δ₀.le
  have q : Budget T := fun i => (w i).trans ((u i).whole δ₀.le)
  have k := Paid.input (F:=F) (a:=z₀) (T:=T)
  have t := pay_limit k.fst.fst.fst.fst q (fun i =>
    (base_log (u i).space.cols).trans ((base_le _).trans
      (((u i).cost δ₀.le).trans ((u i).whole δ₀.le))))
  apply ((t.pair (k.fst.pair k.snd.fst)).pair k.snd.snd).seq
  refine Paid.loop (a:=z) (n:=l) (s:=state) q w 1 (fun i => ?_) Paid.input.fst.fst Paid.input.snd ?_
  · simpa only [Nat.cast_one,one_mul] using (u i).outer δ₀.le
  let A := fun i : Tick l => ((z i.1,i.2.val),state i.1 i.2.val)
  let V := fun i : Tick l => W i.1
  have u₁ : Budget V := fun i => w i.1
  have w₁ := Paid.input (F:=F) (a:=A) (T:=V)
  have v := w₁.fst.fst.fst.snd
  have m₁ := w₁.fst.fst.fst.fst
  have d := pay_pos v.snd m₁ w₁.fst.snd u₁
  exact (v.fst.pair (d.pair (v.snd.pair w₁.snd))).seq (pay_band (ι:=Tick l) δ₀
    (fun i => u i.1) (fun i => e i.1)
    (fun i => r i.1 i.2.val) (fun i => state i.1 i.2.val))

end NR15.Hull

