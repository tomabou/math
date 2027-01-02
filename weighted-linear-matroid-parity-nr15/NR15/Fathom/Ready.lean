import NR15.Fathom.Check

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Fathom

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


variable {all high : ι → Bool}
set_option quotPrecheck false
local notation "in₀" => fun i => setup (n₀ i) (d₀ i) (scale i) (f i) (a i) (p i) (g i) (key i)
    (all i) (high i)
local notation "cur₀" => fun i => ready ((in₀) i)
local notation "cap₀" => fun i => allowance (N₀ i) (h₀ i)

theorem pay_ready (v : ∀ i, Pays (n₀ i) (N₀ i) (h₀ i) (f i) (a i)) :
    Paid F (in₀) (cur₀) (cap₀) := by
  let A := (in₀)
  let T := (cap₀)
  have b : Budget T := fun _ => Pays.budget ..
  have r := Paid.input (F:=F) (T:=T) (a:=A)
  have x := r.snd.fst.fst
  have y := (r.fst.fst.pair x.fst).thenFixed fixed_file b
  have z := (r.fst.fst.fst.pair x).seq (pay_ranges v p)
  have e := (y.pair z).seq ((Fast.paid_cache _).mono (fun i => (v i).cache_cost (d₀ i) (p i)))
  have q := ((r.fst.fst.fst.pair r.fst.snd).pair x.fst).pair x.snd.fst
  have j := q.seq (pay_borders v)
  have u := (r.fst.fst.fst.pair (z.pair r.snd.fst.snd)).seq
    (Ruler.pay_entries _ b (fun i => (v i).grid_fee le_rfl))
  let t := (e.pair r.snd.snd.fst).pair ((u.pair j).pair r.snd.snd.snd)
  exact y.pair (z.pair (t.seq (pay_flags _ b (fun i => (v i).inner))))


end NR15.Fathom
