import NR15.Tier.SrShade

/-! While a local correction is in effect, transport the uncorrected
table as well. Keep a second stack whose suspended headers are empty
and whose discarded cells have been cleared. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {s : Bundle F} {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}
variable {b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z}
  {N : (Fin n → F) →ₗ[F] (Fin n → F)}
open Archive
open NR53.Phys.Reader.Collect

namespace Dual

abbrev Aux (F : Type) := Grid F × Mem (Pile F)
abbrev View (F : Type) := Screen.Bundle F × Aux F

def restore (v : View F) (i : ℕ) :=
  let g := (update v.1).1.1
  repaint (Archive.empty F (cols g) (rows g)) (v.2.2 i) (g.2 i)

def renew (v : View F) : View F :=
  (update v.1,advance v.1.1.1 (read v.1.1) v.2.1,tab (blankPile F) (cols v.1.1.1) (restore v))

theorem refreshed (v : View F) (e : v.1.1.1 = thin z)
    (t : (update v.1).1.1 = thin (hopBack z))
    (u : v.2.2 = cap (cols z) (rows z) z) :
    (renew v).2.2 = cap (cols (hopBack z)) (rows (hopBack z)) (hopBack z) := by
  funext i
  have m : cols (hopBack z) = cols z := rfl
  have y : cols v.1.1.1 = cols z := by rw [e];rfl
  change tab _ (cols v.1.1.1) _ i = _
  rw [y,cap,m]
  by_cases b : i < cols z
  · rw [tab_in _ _ b,tab_in _ _ b]
    rw [restore,t,u,cap,tab_in _ _ b]
    exact painted (delta_step i b) _
  rw [tab_out _ _ (le_of_not_gt b),tab_out _ _ (le_of_not_gt b)]

theorem paid_renew (v : I → View F) :
    Paid F v (fun i => renew (v i)) (fun i => fee (v i).1) := by
  let a := fun i => (v i).1
  let b := fun i => (v i).2
  have r := Paid.input (F:=F) (a:=v) (T:=fun i => fee (v i).1)
  have t := r.fst.seq (paid_update a)
  have q := r.fst.fst.seq ((paid_read _).mono (fun i => cost_le (a i)))
  have u := (r.fst.fst.fst.pair (q.pair r.snd.fst)).seq
    ((paid_advance _).mono (fun i => cost_le (a i)))
  have x : Fixed F (fun p : (Cabinet F × Mem (Pile F)) × ℕ =>
      repaint (Archive.empty F (cols p.1.1) (rows p.1.1)) (p.1.2 p.2) (p.1.1.2 p.2)) := by
    circuit
  let states := fun i => ((update (a i)).1.1,(b i).2)
  have d : Fixed F (fun p : Cabinet F × Mem (Pile F) => cols p.1) := by circuit
  have m : Fixed F (fun _ : Cabinet F × Mem (Pile F) => blankPile F) := by circuit
  exact t.pair (u.pair ((t.fst.fst.pair r.snd.snd).seq
    (d.payTab m x states (fun _ => fee_pos _) (fun _ => (rows_le _).2.1))))

end Dual
end NR15.Small.Screen

