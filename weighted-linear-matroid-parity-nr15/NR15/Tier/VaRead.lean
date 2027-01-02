import NR15.Tier.VaStep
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


variable {i k : Fin n}

theorem read (a : Site x X ρ j f) (p : Level.Sound n X) (K : Grid F)
    (u : currentPin n X i = j) (v : currentPin n X k = j)
    (e : Wave.ink X i) (g : ¬ Wave.ink X k)
    {ri ci y z d : ℕ} (b : d ≤ (Level.directory X).1)
    (r : ri < smallRows x (clock x X)) (c : ci < smallCols x (clock x X))
    (ra : readAt (offer X K) (clock x X) (back x) (Deal.rows x) ri = (back x i.val,y))
    (ca : readAt (offer X K) (clock x X) (back x) (2*pairs x) ci = (back x k.val,z))
    (w : min y z = localTime x X d) :
    generate x (offer X K) ri ci = Wave.evolution X K d i k := by
  let T := clock x X
  let V := offer X K
  let h := smallRows x T
  let l := smallCols x T
  let A := readR x V T (back x)
  let B := readC x V T (back x)
  have s : A ri = (back x i.val,y) := (tab_in _ _ r).trans ra
  have t : B ci = (back x k.val,z) := (tab_in _ _ c).trans ca
  have lt : localTime x X d ≤ h := by
    have o := (past_mono (chosen x (Wave.queue X))) b
    change localTime x X d ≤ localTime x X (Level.directory X).1 at o
    rw [localEnd a] at o
    exact o.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have ht : PartialMove.time h A B ri ci = localTime x X d := by
    rw [PartialMove.time,s,t]
    exact (congrArg (min h) w).trans (min_eq_right lt)
  have m : 0 < l := lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_left _ _)
  have z : Exact h l (origin x V T) (scheme x V T (back x)) A B (generate x V) :=
    exact_result _ _ (computed m (known a V T))
  rw [z _ r _ c (by rw [s];exact back_bound a _ _) (by rw [t];exact back_bound a _ _),ht,s,t]
  obtain ⟨i,rfl⟩ := (a.original _).mpr u
  obtain ⟨k,rfl⟩ := (a.original _).mpr v
  rw [axis_back a,axis_back a]
  exact synced a p K d b i k e g

theorem zeroR (a : Site x X ρ j f) (K : Grid F)
    (u : currentPin n X i = j) (e : Wave.ink X i) :
    back x i.val < smallRows x (clock x X) ∧
    readAt (offer X K) (clock x X) (back x) (Deal.rows x) (back x i.val) =
      (back x i.val,(clock x X).1) := by
  obtain ⟨i,rfl⟩ := (a.original _).mpr u
  rw [axis_back a]
  have y := (side a i).mpr e
  exact ⟨y.trans_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..)),ite_eq_left y⟩

theorem zeroC (a : Site x X ρ j f) (K : Grid F)
    (u : currentPin n X i = j) :
    readAt (offer X K) (clock x X) (back x) (2*pairs x) (back x i.val) =
      (back x i.val,(clock x X).1) :=
  ite_eq_left (back_axis a u).1

theorem before (a : Site x X ρ j f) (K : Grid F)
    (h : tracked p j q) (r : ℕ) :
    readAt (offer X K) (clock x X) (back x) r (r+localTime x X (Wave.time q)) =
      (back x (hub p q).val,localTime x X (Wave.time q)) := by
  have e : (clock x X).2 (localTime x X (Wave.time q)) = Wave.time q := (stamp a h).2.1
  rw [readAt,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,
    e,show (offer X K).2.1 = Wave.queue X from rfl,Wave.queue_time]
  rfl

end NR15.Tier.Deal.Mini
