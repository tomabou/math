import NR15.Cone.Maps
import NR15.Cedar.Compare
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}

theorem order_on {w c : Mem Bool}
    (v : Assign (Restart.sort w c r) e (fun i => c i.val))
    (g : ∀ i ∈ Z, c (e i).val = true ↔ (e i).val < d) : StrictMonoOn e Z := by
  intro i y₀ j y₁ t
  let a := fun k => w k && c k
  let b := fun k => w k && !c k
  let d₀ := enumerate a r
  let h := enumerate b r
  have u (i) : (Restart.concat d₀ h).2 i.val = (e i).val := v.label i
  have z : d₀.1 + h.1 = m := v.size
  have q : i.val < j.val := t
  have j' := j.isLt.trans_eq z.symm
  by_cases x : j.val < d₀.1
  · change (e i).val < (e j).val
    rw [← u,← u,Restart.concat_at _ _ (q.trans j'),Restart.concat_at _ _ j',
      ite_eq_left (q.trans x),ite_eq_left x]
    exact enum_mono r a _ _ q x
  have s (i : Fin m) (p : i ∈ Z) : i.val < d₀.1 ↔ (e i).val < d := (v.row i).trans (g _ p)
  by_cases y : i.val < d₀.1
  · exact ((s i y₀).mp y).trans_le (not_lt.mp (mt (s j y₁).mpr x))
  change (e i).val < (e j).val
  rw [← u,← u,Restart.concat_at _ _ (q.trans j'),Restart.concat_at _ _ j',
    ite_eq_right y,ite_eq_right x]
  have z' : j.val - d₀.1 < h.1 := by omega
  exact enum_mono r b _ _ (by omega) z'

theorem wins [NeZero m] (v : Played (orderTag n f) G π)
    (w : Maps e f y.tape) (u : G ⊆ Set.range e)
    (p : ∀ i, e i ∈ G → y.table.2 i.val = π (e i))
    (t : o < y.count) (a : StrictMonoOn e (Old.area m y.tape o)) : Wins y m o := by
  have b := Vote.better (x:=y) v w.slots u p
  have c := v.ordering (x:=y) w.slots u p
  intro j g i m r s
  have h := b _ t _ g _ m r s
  refine ⟨h.1,fun x₀ => ⟨(h.2 x₀).1,fun z => ?_⟩⟩
  refine (Cedar.compare (i:=i) (j:=j) c ?_ t.le).mp ((h.2 x₀).2 z)
  change tab 0 n id (e i).val ≤ tab 0 n id (e j).val ↔ _
  rw [tab_in _ _ (e i).isLt,tab_in _ _ (e j).isLt]
  obtain ⟨k,w₀,h₀⟩ := w.live.named _ t
  have eq : k = j := Fin.ext (h₀.symm.trans g)
  exact a.le_iff_le m (eq ▸ w₀)


end NR15.Cone
