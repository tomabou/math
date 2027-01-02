import NR15.Flag.Brief

/-! Recover the new bare frame from the old full-horizon routine. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool NR53.Phys NR53.Phys.Uncut
open Consent Finset Renew
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {n : ℕ} {d : 0 < δ}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F} {V : I → RankedGrid F}
  {W : I → Grid F} {A : I → ℝ}

theorem Waiting.board (q : Waiting d t s n) :
    Board t (freshen t s) 1 (fullPeriod t (freshen t s)) (Renew.order t s s.1.1) := by
  let m := Chart.renew (page t s s.1.1) s.2.2
  obtain ⟨_,_,a⟩ := q.prepared.sites
  exact ⟨q.prepared,Nat.one_pos,a.eligible.pos.trans_le a.eligible.upper,
    q.current.stay.filled (m:=m),q.current.stay.rank (m:=m) _⟩

def passage (t : Digit.Stage F) (s : Digit.Frame F) := plan t s (fullPeriod t s)
def receipt (x : Motion.Task F) (w : Grid F) :=
  (Motion.tail x,Digit.skin (Motion.endAt x),Motion.tip x,w)

theorem receipt_eq (u : Active t s) (w : Grid F) :
    ((Window.result (job t s) w).1.2,(Window.result (job t s) w).2) =
      receipt (passage t s) w := by
  obtain ⟨_,_,a⟩ := u.sites
  unfold passage plan
  rw [a.complete]
  rfl

theorem paid_receive (u : ∀ i, Board (T i) (X i) 1 (fullPeriod (T i) (X i)) (V i))
    (b : Budget A) (m : ∀ i, (Digit.width (X i) : ℝ) ≤ A i) :
    Paid F (fun i => (Digit.bare (X i),Window.result (job (T i) (X i)) (W i)))
      (fun i => Digit.bare (goal (T i) (X i) (fullPeriod (T i) (X i)))) A := by
  let a i := (Digit.bare (X i),Window.result (job (T i) (X i)) (W i))
  have p := Paid.input (F:=F) (a:=a) (T:=A)
  have g := (p.snd.fst.snd.pair p.snd.snd).congr
    (fun i => receipt_eq (u i).toActive (W i))
  have l := g.snd.fst.seq (Window.paid_leaf _ b (fun i => by
    change ((Motion.endAt (plan (T i) (X i) (fullPeriod (T i) (X i)))).1.1.1.1.1:ℝ) ≤ _
    rw [(u i).launch.shape];exact m i))
  have y := p.fst.fst.snd.snd.snd
  have z := g.snd.fst.pair ((y.fst.fst.pair
    (l.congr (fun i => (u i).launch.price))).pair y.snd)
  exact (p.fst.fst.fst.pair (g.fst.pair z)).pair p.fst.snd

end NR15.Flag.Station

