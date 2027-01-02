import NR15.Return.Done

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boundary


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}

/- The rule test uses the price tree and the live bits only. There is
no access to a reconstructed table or to any of its entries. -/
def inquiry (t : Stage F) (a : Port.Book F) :=
  Forest.request t.rows t.pairs t.array.2.2 (t.a.2.2.2.1,a.2.1) a.1.2

def special (t : Stage F) (a : Port.Book F) :=
  (planTo (inquiry t a) 0).1.2

theorem wide (t : Stage F) (u : Port.Data F) :
    Station.wide t (Port.finish t u) = special t u.2 := rfl

theorem room (t : Stage F) : (↑(4*t.rows:ℕ):ℝ) * (↑(4*t.rows:ℕ):ℝ) ≤
    (↑(span t * radius t * radius t : ℕ):ℝ) := by
  rw [← Nat.cast_mul,Nat.cast_le,mul_assoc (span t)]
  calc
    4 * t.rows * (4 * t.rows) = 16*t.rows*t.rows := by ring
    _ ≤ span t * (radius t*radius t) :=
      Nat.mul_le_mul (by unfold span; omega) (radius_bound t).1

def toll (t : Stage F) : ℝ := ↑(span t * radius t * radius t : ℕ)

variable (T : I → Stage F) (A : I → Port.Book F)

theorem cover : Square (fun i => 4*(T i).rows) (fun i => toll (T i)) :=
  ⟨fun i => Nat.mul_pos (by decide) (T i).bounds.2.1,fun _ => room _⟩

theorem paid_special :
    Paid F (fun i => Engine.packet (T i) (A i))
      (fun i => special (T i) (A i)) (fun i => toll (T i)) := by
  have g := cover T
  have z := Paid.input (F:=F) (a:=fun i => Engine.packet (T i) (A i)) (T:=fun i => toll (T i))
  have a := z.fst.fst.fst
  have b := z.fst.snd
  have y := a.fst.pair (a.snd.snd.pair
    ((z.fst.fst.snd.fst.pair b.snd.fst).pair b.fst.snd))
  exact ((y.pair ((Fixed.num 0).paid _ g.budget)).seq
    (paid_planTo (r:=fun i => inquiry (T i) (A i)) (M:=fun _ => 0) g
      (fun i => by change (T i).rows < _;have := (T i).bounds;omega)
      (fun i => by change (T i).a.2.2.2.1+1 < _;have := (T i).bounds;omega))).fst.snd


end NR15.Boundary
