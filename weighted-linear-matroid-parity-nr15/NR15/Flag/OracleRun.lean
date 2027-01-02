import NR15.Flag.OracleStage

/-! End-to-end uniform program for a stationary call after an optional
pivot. The paid input is the bare frame, the physical answer inducing
that pivot and the maximum-call bit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Oracle
open NR53 NR53.Branched NR53.Packing NR53.Recovery NR53.Branched.Restitch
open NR53.Substitute.Pool NR53.Ordinary
open NR15.Flag.Renew
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Answer} {all : Bool} {h n b : ℕ}

theorem Live.budget (a : Live t s u) (d : 0 < δ) (r : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n)
    (lim : h ≤ b*b) (big : all = true → h ≤ b)
    (l : Small s (200*n)) (g : (chosen t.rows u.2).card ≤ 2*b) :
    ∃ z, Fits δ (ask t s u all) (slots t s u) z (Renew.bill δ h n b) := by
  have q := a.room r p lim big
  obtain ⟨k,z,c,_,w,δ₀⟩ := a.legal all
  have j : Oracle.legal (ask t s u all).plan z := ⟨k.pos,_,_,_,_,δ₀⟩
  have m : gain (ask t s u all).plan ≤ b := by
    have y : 2 * gain (ask t s u all).plan ≤ (chosen t.rows u.2).card := (a.sound d all).count
    omega
  have B := a.allowed.room r p l
  refine ⟨z,a.order all,j,q.fit d j c w k.cap m,?_,q.init d,q.span d⟩
  refine (a.allowed.billing d).build.trans ((B.book_bound d).trans ?_)
  apply le_trans _ (q.page d)
  have e : 0 ≤ Rounds.trimmedPage δ (40*(h*h)) (200*n) :=
    (show (0:ℝ) ≤ (40*(h*h):ℕ)*(200*n:ℕ) by positivity).trans (B.rectangle d)
  exact mul_le_mul_of_nonneg_right (by norm_num) e

def fee (δ : ℝ) (h n b : ℕ) :=
  Renew.bill δ h n b * (1+17*(logFactor (200*n):ℝ))

def source (t : Digit.Stage F) (s : Digit.Frame F) (u : Answer) (all : Bool) :=
  (Renew.input t s u,all)

def start (t : Digit.Stage F) (s : Digit.Frame F) (u : Answer) (all : Bool) :=
  (Window.plain (ask t s u all),slots t s u)

variable {T : I → Digit.Stage F} {X : I → Digit.Frame F} {U : I → Answer}
  {B : I → Bool} {H N Q : I → ℕ}

theorem paid_start (B : I → Bool) (d : 0 < δ) (a : ∀ i, Live (T i) (X i) (U i)) :
    Paced F (fun i => source (T i) (X i) (U i) (B i))
      (fun i => start (T i) (X i) (U i) (B i))
      (fun i => time δ (T i) (X i)) (fun i => lag (X i)) := by
  let A := fun i => source (T i) (X i) (U i) (B i)
  let W := fun i => time δ (T i) (X i)
  let G := fun i => lag (X i)
  have w : Budget W := fun i => (a i).allowed.one d
  have x := Paid.input (F:=F) (a:=A) (T:=W)
  have m := x.fst.fst.snd.fst.snd.snd.fst.fst.fst.fst.fst.snd
  have y := m.thenFixed ((Fixed.num 5).times Fixed.var) w
  have f := x.fst.fst.fst.fst.fst.pair
    (x.fst.snd.pair (y.pair (((Fixed.num 0).paid A w).pair x.snd)))
  have u := (x.fst.paced G).seq (paid_full d (fun i => (a i).allowed))
  exact (u.fst.fst.pair (f.paced G)).pair u.snd

theorem paid_answer (d : 0 < δ) (a : ∀ i, Live (T i) (X i) (U i))
    (r : ∀ i, (T i).rows ≤ H i * H i) (p : ∀ i, (T i).pairs + H i * H i ≤ N i)
    (lim : ∀ i, H i ≤ Q i * Q i) (big : ∀ i, B i = true → H i ≤ Q i)
    (l : ∀ i, Small (X i) (200*N i))
    (g : ∀ i, (chosen (T i).rows (U i).2).card ≤ 2*Q i) :
    Paced F (fun i => source (T i) (X i) (U i) (B i))
      (fun i => solution d (T i) (X i) (U i) (B i))
      (fun i => fee δ (H i) (N i) (Q i)) (fun i => logFactor (200*N i)) := by
  choose Z z using fun i => (a i).budget d (r i) (p i) (lim i) (big i) (l i) (g i)
  have e (i) : 0 ≤ Renew.bill δ (H i) (N i) (Q i) :=
    zero_le_one.trans ((Reading.budget _).trans (z i).initial)
  refine (((paid_start B d a).mono ?_).cap
    (fun i => (a i).allowed.lag_le (r i) (p i))).seq ((Oracle.run d z _).mono ?_)
  · intro i
    exact ((a i).allowed.rate (r i) (p i) (l i) (lim i) d).trans
      (le_mul_of_one_le_right (e i) (le_add_of_nonneg_right (by positivity)))
  · intro i
    have j := (a i).tariff (r i) (p i) (l i) d
    unfold fee
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (e i)
    exact_mod_cast j

end NR15.Flag.Oracle

