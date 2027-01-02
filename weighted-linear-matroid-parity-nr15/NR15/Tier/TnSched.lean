import NR15.Tier.TnPay
import NR15.Tier.TnDates
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk
open NR53 Front Classical NR15.Petal
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m cap goal : ℕ}
  {z : Agenda F} {s : Series F} {cards : Fin n → Agenda F}
  {pairs : Fin n → Fin n × Fin n}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 800000

abbrev Table (F : Type) := Series F × ℕ × Ids

def arrange (s : Series F) (cap : ℕ) : Table F :=
  (s,goalAt s cap,timeline s (goalAt s cap))

def bill (n : ℕ) := NR15.Flag.Merge.price (2*n)

theorem bill_pos (n : ℕ) : 1 ≤ bill n := Flag.Merge.floor _
theorem bill_room (n : ℕ) : (n : ℝ) ≤ bill n :=
  (Nat.cast_le.mpr (show n ≤ 2*n by omega)).trans (Flag.Merge.base _)

theorem pay_keys (a : I → Series F × ℕ) :
    Paid F a (fun i => (2*(a i).1.1,keys (a i).1 (a i).2))
      (fun i => bill (a i).1.1) := by
  have b : Fixed F (fun p : Series F × ℕ => 2*p.1.1) := by wireStep
  have p : Fixed F (fun x : (Series F × ℕ) × ℕ => stamp x.1.1 x.1.2 x.2) := by
    unfold stamp shearAt sound
    simp only [Vault.scheduled_eq]
    wireStep
  exact (b.paid a (fun _ => bill_pos _)).pair
    (b.payTab (.int 0) p _ (fun _ => bill_pos _) (fun _ => Flag.Merge.base _))

theorem pay_arrange (a : I → Series F × ℕ) :
    Paid F a (fun i => arrange (a i).1 (a i).2) (fun i => bill (a i).1.1) := by
  have p := Paid.input (F:=F) (a:=a) (T:=fun i => bill (a i).1.1)
  have q := pay_goal a (fun _ => bill_pos _) (fun _ => bill_room _)
  have r := (p.fst.pair q).seq (pay_keys _)
  exact p.fst.pair (q.pair (r.seq (Clock.pay_unique _)))

structure Chart (n : ℕ) (cards : Fin n → Agenda F)
    (pairs : Fin n → Fin n × Fin n) (cap : ℕ) (m : Table F) : Prop where
  coded : Coded n cards pairs m.1
  choice : Choice cards cap m.2.1
  dates : Dates cards m.2.1 (Clock.count m.2.2) m.2.2.2
  width : m.2.2.1 ≤ 2*n
  bound : Clock.count m.2.2 m.2.1 ≤ 2*n

theorem Coded.arranged (g : Coded n cards pairs s) (y : 0 < n) (p : 0 < cap) :
    Chart n cards pairs cap (arrange s cap) :=
  ⟨g,g.choice y p,g.dates _,(timeline_le s _).trans_eq (congrArg (2*·) g.width),g.bound _⟩

end NR15.Chamber.Desk

