import NR15.Tier.ToPacket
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

structure Sound (b : Box F) : Prop where
  size : extent b.1.2 = Small.Screen.cols (Vault.expand b).1.1
  height : rows b.1.2 = Small.Screen.rows (Vault.expand b).1.1

def charge (b : Box F) :=
  Small.Screen.fee (Vault.expand b) + bill (extent b.1.2)

theorem charge_base (b : Box F) : Small.Screen.fee (Vault.expand b) ≤ charge b :=
  le_add_of_nonneg_right (zero_le_one.trans (bill_pos _))

theorem charge_bill (b : Box F) : bill (extent b.1.2) ≤ charge b :=
  le_add_of_nonneg_left (zero_le_one.trans (Small.Screen.fee_pos _))

theorem charge_size (b : Box F) : (extent b.1.2 : ℝ) ≤ charge b :=
  (bill_room _).trans (charge_bill _)

theorem charge_pos (b : Box F) : 1 ≤ charge b :=
  (bill_pos _).trans (charge_bill _)

theorem charge_limits (b : Box F) (v : Sound b) :
    ((rows b.1.2+1:ℕ):ℝ) ≤ charge b ∧ ((extent b.1.2+1:ℕ):ℝ) ≤ charge b ∧
    ((rows b.1.2+1:ℕ):ℝ)*((extent b.1.2+1:ℕ):ℝ) ≤ charge b := by
  rw [v.height,v.size]
  have m := (Small.Screen.cost_le (Vault.expand b)).trans (charge_base _)
  obtain ⟨r,t,g⟩ := Small.Screen.limits (Vault.expand b).1.1
  exact ⟨r.trans m,t.trans m,g.trans m⟩

theorem pay_finish (v : I → Work F)
    (u : ∀ i, Sound (v i).1.1)
    (p : ∀ i, (times (v i)).1 ≤ 2*extent (bookLib (v i)))
    (r : ∀ i, total (v i) = extent (bookLib (v i))) :
    Paid F v (fun i => finish (v i)) (fun i => charge (v i).1.1) := by
  let T := fun i => charge (v i).1.1
  have a := Paid.input (F:=F) (a:=v) (T:=T)
  have z : Budget T := fun i => charge_pos _
  have e (i : I) :
      ((rows (bookLib (v i))+1:ℕ):ℝ) ≤ T i ∧ ((total (v i)+1:ℕ):ℝ) ≤ T i ∧
      ((rows (bookLib (v i))+1:ℕ):ℝ)*((total (v i)+1:ℕ):ℝ) ≤ T i := by
    rw [r];exact charge_limits _ (u i)
  have g := (a.pair a.fst.fst.snd.fst.fst).seq (pay_grid _ z e)
  have j := (a.pair a.fst.fst.snd.fst.snd).seq (pay_grid _ z e)
  have t := (a.pair g).seq (pay_packet _ z (fun i => by rw [r];exact charge_size (v i).1.1))
  have l := (pay_renew v p).mono (fun i => charge_bill (v i).1.1)
  have o : Paid F v (fun i => samples (v i)) T := by
    apply pay_samples _ z
    intro i
    rw [r]
    change _ ∧ (extent (v i).1.1.1.2:ℝ) ≤ _ ∧ _
    unfold bookLib
    rw [(u i).size]
    obtain ⟨m,t,g⟩ := Small.Screen.rows_le (Vault.expand (v i).1.1)
    exact ⟨m.trans (charge_base _),t.trans (charge_base _),g.trans (charge_base _)⟩
  exact (t.pair l).pair ((g.pair j).pair (a.fst.fst.snd.snd.fst.pair o))

end NR15.Chamber.Desk

