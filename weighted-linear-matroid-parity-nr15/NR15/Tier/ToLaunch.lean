import NR15.Tier.ToSpend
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
open Vault
variable {S : Table F}
set_option maxRecDepth 4000

abbrev Input (F : Type) := (Box F × ℕ) × ℕ
def prepare (u : Input F) : Work F :=
  (u.1,arrange (book (make u.1.1 u.1.2)) u.2)
def launch (u : Input F) := finish (prepare u)

theorem Sound.len {b : Box F} (m : Sound b) (h : ℕ) :
    Desk.size (make b h) = extent b.1.2 := m.size.symm

theorem Sound.charge {b : Box F} (m : Sound b) (h : ℕ) :
    fee (make b h) ≤ Desk.charge b := by
  apply le_trans _ (charge_base _)
  apply le_trans _ (Small.Screen.cost_le _)
  simp only [fee,Small.Screen.cost,Nat.cast_add,Nat.cast_one]
  rw [mul_comm]
  exact le_rfl

theorem Sound.prepared {u : Input F} (m : Sound u.1.1) :
    total (prepare u) = extent (bookLib (prepare u)) := m.len _

theorem pay_prepare (u : I → Input F) (v : ∀ i, Sound (u i).1.1) :
    Paid F u (fun i => prepare (u i)) (fun i => charge (u i).1.1) := by
  let T := fun i => charge (u i).1.1
  have d : Budget T := fun _ => charge_pos _
  have a := Paid.input (F:=F) (a:=u) (T:=T)
  let B := fun i => make (u i).1.1 (u i).1.2
  have b : Paid F u B T :=
    (a.fst.fst.fst.fst.pair a.fst.fst.snd.fst.fst).pair
      ((a.fst.fst.fst.snd.seq (show_cost _ d (fun _ => charge_size _))).pair a.fst.snd)
  have c := b.seq ((pay_book B).mono (fun i => (v i).charge _))
  refine a.fst.pair ((c.pair a.snd).seq ((pay_arrange _).mono ?_))
  intro i
  change bill (size (make _ _)) ≤ _
  rw [(v i).len]
  exact charge_bill _

theorem pay_launch (u : I → Input F) (v : ∀ i, Sound (u i).1.1) :
    Paid F u (fun i => launch (u i)) (fun i => charge (u i).1.1) := by
  refine (pay_prepare _ v).seq (pay_finish _ v ?_ (fun i => (v i).prepared))
  intro i
  rw [← (v i).prepared]
  exact timeline_le _ _

end NR15.Chamber.Desk

