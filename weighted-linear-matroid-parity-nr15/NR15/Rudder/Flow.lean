import NR15.Rudder.Cash

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rudder

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR53.Branched NR53.Branched.Refill NR15.Spur NR15.Hull
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}
  {scale : ι → Mouth.Scale} {key : ι → Mem ℕ}

open NR15.Fathom
variable {A : Type} {z : ι → A} {x : ι → Refill.File F}
    {vs : ι → Fast.Ranges} {sel : ι → Mem Bool} {u : ι → Grid F × Grid F}
    {b₀ : ι → ℕ} {q : ι → Log.Pair F} {v : ι → Bool}

variable {B : ι → ℕ}
set_option quotPrecheck false
local notation "in₁" => fun i => setup (n₀ i) (d₀ i) (scale i) (f i) (a i) (p i) (g i) (key i)
    (e i) false
local notation "agreed" => ∀ i, Scheduled (n₀ i) (d₀ i) (N₀ i) (h₀ i) (Q₀ i) (scale i) (f i)
    (a i) (p i) (g i) (key i) (e i) (B i)

theorem paid_direct (v : agreed) (h : 0 ≤ δ) :
    Paid F (fun i => (in₁ i,u i)) (fun i => direct (in₁ i) (u i))
      (fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i) + B i) := by
  let T := fun i => allowance (N₀ i) (h₀ i) + B i
  have l : ∀ i, allowance (N₀ i) (h₀ i) ≤ T i := fun i =>
    le_add_of_nonneg_right (by positivity)
  have b : Budget T := fun i => (Pays.budget ..).trans (l i)
  have r := Paid.input (F:=F) (T:=T) (a:=fun i => (in₁ i,u i))
  have w := fun i => Pays.start (v i).permit
  have j := r.fst.seq ((pay_ready (p:=p) (key:=key) (all:=e)
    (high:=fun _ => false) (g:=g) (d₀:=d₀) (scale:=scale) w).mono l)
  have n := r.fst.fst.fst.fst
  have d := r.fst.fst.fst.snd
  have z := paid_pair b j.fst j.snd.fst j.snd.snd n d
    (fun i => (v i).permit.space.rows) (fun i => (length_fee (w i)).trans (l i))
    (fun i => ((w i).grid_fee le_rfl).trans (l i))
  have x := paid_act b n d z r.fst.snd.snd.snd.fst r.snd (fun i => (v i).fee)
  apply x.grow 6
  intro i
  dsimp only [T]
  have t := Pays.reduced (v i).permit h
  norm_num only [Nat.cast_ofNat] at t ⊢
  linarith only [t,Nat.cast_nonneg (α:=ℝ) (B i)]


end NR15.Rudder
