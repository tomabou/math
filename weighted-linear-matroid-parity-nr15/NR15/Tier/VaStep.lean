import NR15.Tier.VaJob
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Front NR53.PartialMove NR53.Phys.Bands
open NR15.Tier.Fold NR15.Run Finset Matrix Classical
open NR15.Tier.Market (plant plant_at pay_plant)
variable {F : Type} [Field F] [DecidableEq F]
  {x : Hand F} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n}
  {f : Axis x ↪ Fin n} {K : Grid F} {p : Level.Sound n X} {a : Site x X ρ j f}
  {m s t : ℕ} {q : Fold.Slot X}


def agrees {X : Cabinet F} (x : Hand F) (f : Axis x ↪ Fin n) (E D : Grid F) :=
  ∀ i k : Axis x, Wave.ink X (f i) → ¬Wave.ink X (f k) →
    E (number x i).val (number x k).val = D (f i).val (f k).val

theorem step (a : Site x X ρ j f) (e : tracked p j q)
    {E D : Grid F} (h : agrees (X:=X) x f E D) :
    agrees (X:=X) x f
      (change (crop x (back x) (Wave.schedule X (Wave.time q))) E)
      (change (Wave.schedule X (Wave.time q)) D) := by
  intro i k u v
  obtain ⟨r,w⟩ := (a.original (hub p q)).mpr e
  rw [Wave.slot_op,Wave.op_eq p]
  by_cases c : Wave.ink X (hub p q)
  · rw [ite_eq_left c,row_eq,change]
    simp only [vec,cov,factor,crop,scaledSide,byRow,vector_at a]
    rw [← w] at c ⊢
    rw [axis_back a,h _ _ u v,h _ _ c v]
    ring
  rw [ite_eq_right c,col_eq,change]
  simp only [vec,cov,factor,crop,scaledSide,byCol,vector_at a]
  rw [← w] at c ⊢
  rw [axis_back a,h _ _ u v,h _ _ u c]
  ring

theorem step_idle (a : Site x X ρ j f) (p : Level.Sound n X) (e : ¬tracked p j q)
    {E D : Grid F} (h : agrees (X:=X) x f E D) :
    agrees (X:=X) x f E (change (Wave.schedule X (Wave.time q)) D) := by
  intro i k u v
  rw [Wave.move_eq p,ite_eq_right (fun z => e (local_core a z.1))]
  exact h _ _ u v

abbrev clock (x : Hand F) (X : Cabinet F) := ticks x (Wave.queue X)
abbrev localGrid (x : Hand F) (X : Cabinet F) (K : Grid F) :=
  let u := offer X K
  execute (origin x u (clock x X)) (scheme x u (clock x X) (back x))

theorem synced (a : Site x X ρ j f) (p : Level.Sound n X) (K : Grid F)
    (d : ℕ) (b : d ≤ (Level.directory X).1) :
    agrees (X:=X) x f (localGrid x X K (localTime x X d))
      (execute (Wave.source (Fold.book X) K) (Wave.schedule X) d) := by
  induction d with
  | zero =>
    intro i k u v
    have y : (number x i).val < smallRows x (clock x X) :=
      ((side a i).mpr u).trans_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    have z : (number x k).val < smallCols x (clock x X) :=
      (number x k).isLt.trans_le (Nat.le_add_right ..)
    change origin x (offer X K) (clock x X) _ _ = Wave.source (Fold.book X) K _ _
    rw [origin,rectangle_in _ y z,a.address,a.address,
      Wave.source,rectangle_in _ (Wave.short u) (Wave.small p _)]
    rfl
  | succ d ih =>
    obtain ⟨q,rfl⟩ := Wave.covers X d b
    have l := ih (Nat.le_of_succ_le b)
    rw [localTime,past_step,execute]
    by_cases e : tracked p j q
    · obtain ⟨c,t,_⟩ := stamp a e
      rw [ite_eq_left ((keyAt a p q).mpr e)]
      unfold localTime at c t
      rw [localGrid,execute,scheme,clock,tab_in _ _ c,t]
      exact step a e l
    rw [ite_eq_right (mt (keyAt a p q).mp e)]
    exact step_idle a p e l

end NR15.Tier.Deal.Mini
