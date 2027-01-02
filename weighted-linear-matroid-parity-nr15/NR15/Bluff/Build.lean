import NR15.Bluff.Order

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay



open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}

open NR15.Boat NR15.Root.High.Logbook
variable {q : Run x} {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}


open NR15.Shore NR15.Tangent
set_option maxHeartbeats 270000
set_option quotPrecheck false
open NR53.Phys.Bands NR53.Wedge.Spin NR15.Canopy NR53.Branched.Refill

open NR15.Bluff NR15.Jet
local notation "wo" => wide₀ x
local notation "wn" => wide₁ x
local notation "where₀" => tree₀ x
local notation "arr" => peeled x
local notation "pay₀" => Review.tollAt a.q.u.owner a.q.z.hit
local notation "P₀" => Old.area wo (peeled x)
variable {i j : Fin (wide₁ x)} {l : ℕ}


abbrev chart (x : Attempt F c) := Branched.start (Digit.skin (warehouse (s₁ x))) 0
abbrev Return.light (a : Return δ k x) (key : Mem ℕ) : Bluff.Book F :=
  (chart x,census x,a.lineIn key)
abbrev charge (x : Attempt F c) : ℝ := (wide₀ x:ℝ) *
  (((census x).1:ℝ) + rank₀ x + 1)*logFactor (heightSum (tree₀ x)+1)

variable (r : ∀ i, Fits (A i) (T i) (E i))
include r

theorem pay_census (p : 0 < δ) :
    Paid F (instanceIn X) (fun i => census (X i)) T := by
  have u := Jet.old_room r
  have y := (Jet.incoming_sheet r p).seq (Contact.paid_feed _ u u.n)
  have z : Paid F (instanceIn X) (fun i => Contact.feed (Bay.entry (X i))) T :=
    y.congr fun i => Contact.slimFeed _
  exact (z.seq (Flip.paid_build _ u.budget
    (fun i => (Nat.cast_le.mpr (le_of_eq (Jet.input_size (X i)))).trans (u.n i)))).snd.fst

theorem pay_chart :
    Paid F (instanceIn X) (fun i => chart (X i)) T := by
  have w := Paid.input (a:=instanceIn X) (F:=F) (T:=T)
  have v := w.fst.snd.fst.snd.fst.snd.fst.snd.snd.fst
  exact (v.pair ((Fixed.num 0).paid _ (Jet.budget r))).thenFixed Branched.fixed_start (Jet.budget r)

theorem pay_money (p : 0 < δ) :
    Paced F (instanceIn X) (fun i => Bluff.money (A i).punch) T E := by
  have w := Jet.begin_batch r p
  have b : Paced F (instanceIn X) (fun i => (A i).punch) T E :=
    w.snd.fst.fst.fst.pair (w.snd.snd.fst.snd.pair w.fst.fst.snd.snd.snd.fst.fst)
  apply b.thenPaid
  apply Bluff.money_paid (Jet.budget r)
  intro i
  exact (Nat.cast_le.mpr (show wide₁ (X i) ≤ fund (X i) from by
    have := Jet.space (X i);omega)).trans (r i).space

theorem pay_log (p : 0 < δ) (v : Paced F (instanceIn X) B T E)
    (le : ∀ i, charge (X i) ≤ T i) :
    Paced F (instanceIn X) (fun i => (A i).log (B i)) T E := by
  have w := Jet.begin_batch r p
  have u := w.snd.fst.fst.fst.pair (((Jet.read_index r p).paced E).pair ((pay_money r p).pair v))
  have c : Paced F (instanceIn X) (fun i => (A i).light (B i)) T E :=
    ((pay_chart r).paced E).pair (((pay_census r p).paced E).pair u)
  refine (c.thenPaid (Bluff.table_paid (Jet.budget r) ?_)).congr (fun i => rfl)
  intro i
  have y := le i
  rw [charge,mul_assoc] at y
  exact y


end NR15.Bay
