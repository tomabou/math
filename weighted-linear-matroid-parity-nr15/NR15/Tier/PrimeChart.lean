import NR15.Tier.PrimeBalance
import NR53.OrientNew
/-! Simultaneous certification of the normalized chart,
the ordinary signed dictionary and the first pair addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Prime
open NR53 NR53.Phys NR53.Skew NR53.Front NR53.Wedge NR53.Branched
open NR53.Phase NR53.Ordinary NR53.Packing Finset Matrix
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p n h : ℕ}
  {J : Selection p} {S : Selection r} {A B : Mat F r p}
  {L : Prices r h} {c : Fin p → ℤ}

variable {s : Ordinary.State F} {u v : Mem ℤ}

def chartAt (s : Ordinary.State F) (u v : Mem ℤ) :=
  load (Ordinary.post s u v) (pairTips s)

theorem dimensions (d : Ordinary.Valid s) :
    rowCount (roster s) ≤ 2*s.1.rows ∧
    Ordinary.count (roster s) ≤ 2*(s.1.pairs+s.1.rows) := by
  obtain ⟨o⟩ := d.order
  have := o.rows
  have := o.total
  unfold Ordinary.count rowCount
  omega

theorem traced {N : Family F (Fin n) (Name p S)} {R : Hubs N (Name p S)}
    {e : LocalAxes J S ≃ Fin r} {place : End p S → Fin n} {f : Fin n → Prop}
    {y : Ordinary.Key F} {a : Mem ℕ}
    (q : SignedChart A e c L R place f y.1)
    (z : ∀ i : ↥S, y.2 i.val.val = (R.tip (.inr i)).val)
    (m : ∀ i : Fin p, a i.val = (place (.inl i,false)).val)
    (j : J = ∅) (k : S = univ) :
    Chart.AlignedAt A J S (load y a) := by
  apply Chart.mark (a:=layout (original q.toPhysical c L)) q.layout.length.symm
    (names (y:=y) (b:=a) q z m)
  have t : readable n (install y) = N.B := by
    ext i l
    exact (Flip.init q.layout).read i l
  rw [show (load y a).2.1 = install y from rfl,t]
  exact base_balance q.toPhysical j k c L

structure Started (s : Ordinary.State F) (A : Mat F s.1.rows s.1.pairs)
    (L : Prices s.1.rows h) (y : Surface F) : Prop where
  full : Branched.Full A s.1.weight L (s.1.decode s.2.1) (singles s) s.2 y
    (prepareLedger s.1.pairs y)
  ordered : anchored y.1
  aligned : Chart.AlignedAt s.1.matrix (s.1.decode s.2.1) (singles s) y
  sides : Chart.Sides (s.1.decode s.2.1) y

set_option maxHeartbeats 800000 in
theorem opened {A : Mat F s.1.rows s.1.pairs} {L : Prices s.1.rows h}
    (t : Axial A s.1.weight s.1.matrix (fun i => u i.val)
      (fun j => v (2*j.1.val+leg j.2)))
    (r : ∀ i : Fin s.1.rows, u i.val = -(2*L.price i))
    (j : s.1.decode s.2.1 = ∅) (k : singles s = univ) :
    Started s A L (chartAt s u v) := by
  have z₀ : Tight A s.1.weight L ∅ univ (s.1.decode s.2.1) (singles s) := by
    rw [j,k]; exact Tight.refl (completed_empty _)
  have d : Ordinary.Valid s := (same_completed t.plane _ _).mpr z₀.basis
  obtain ⟨o⟩ := d.order
  have p := Order.physical s.1 o d
  have w := signed_price (x:=(post s u v).1) t r z₀ p o.place.surjective
    (o.flat _).input (o.pivot_cost u v)
  have z (i : ↥(singles s)) :=
    (o.slot i).trans (congrArg Fin.val (p.tip_slot (.inr i)).symm)
  refine ⟨?_,anchor_seed (y:=post s u v) w,
    traced (y:=post s u v) (a:=pairTips s) w z o.pair_tip j k,
    Restart.ordinary (u:=u) (v:=v) d⟩
  have a : Light (singles s) (seed (post s u v)) := by
    apply light_seed (y:=post s u v) w
    intro i
    change Ordinary.slots _ _ _ < rowCount _
    rw [o.slot i]
    have b := (o.units i).isLt
    simp only [unitName,o.place_val,Order.number,leg,Bool.false_eq_true,ite_false,rowCount]
    omega
  have e := standard (y:=post s u v) (b:=pairTips s) w z
    o.pair_tip (same_completed t.plane) z₀.basis
    (show Masks s.2 (s.1.decode s.2.1) (singles s) from
      ⟨fun i => by simp [Input.decode],fun i => by simp [singles]⟩)
  refine ⟨⟨a,e.1,_,_,_,_,e.2.1,e.2.2,
    indexed_seed (y:=post s u v) (b:=pairTips s) w z o.pair_tip a,
    initial_sync w ?_⟩,seed_quote _⟩
  intro i
  change signs (Flip.first _ (rowCount (roster s))) (o.place (.inl i,false)) =
    signs (Flip.first _ (rowCount (roster s))) (o.place (.inl i,true))
  simp [signs,Flip.first,Hubs.side,small_mem,Order.place_val,rowCount,leg]
  split_ifs <;> first | rfl | omega

end NR15.Digit.Prime
