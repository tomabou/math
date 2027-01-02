import NR15.Tier.VaCost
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
  {s t : ℕ} {q : Fold.Slot X}

variable {I : Type*} {T : I → ℝ}
  (H : I → Hand F) (U : I → Offer F) (t : I → Ids) (b : I → Mem ℕ)
  (v : ∀ i, smallRows (H i) (t i) ≤ rack (H i)) (l : ∀ i, yard (H i) ≤ T i)
  (c : ∀ i, ((Deal.file (H i)).1:ℝ) ≤ T i)

theorem dense :
    Dense F (9/4+1/4) (fun i => smallRows (H i) (t i)) (fun i => smallCols (H i) (t i)) :=
  ⟨square_product F _ (by norm_num),by norm_num,fun _ => Nat.succ_pos _,fun _ => Nat.le_add_left _ _⟩

abbrev ticksAt (H : I → Hand F) (U : I → Offer F) (i : I) := ticks (H i) (U i).2.1
variable (m : ∀ i, smallRows (H i) (ticksAt H U i) ≤ rack (H i))
include m l c

theorem pay_samples :
    Paid F (fun i => (H i,U i)) (fun i => samples (H i) (U i)) T := by
  let z := fun i => (H i,U i)
  let y := ticksAt H U
  have r : Budget T := (yard_budget H).grow l
  have u := Paid.input (F:=F) (a:=z) (T:=T)
  have k : Paid F z y T :=
    Fixed.enumerate (show Fixed F (fun y : Hand F × Offer F => (Deal.file y.1).1-1) by circuit)
      (show Fixed F (fun y : (Hand F × Offer F) × ℕ => chosen y.1.1 y.1.2.2.1 y.2) by circuit)
      z r (fun i => (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (c i))
  have w : Paid F H (fun i => back (H i)) T :=
    pay_plant (.num 0) (show Fixed F (fun y : Hand F => 2*pairs y) by circuit) (.bit true)
      (show Fixed F (fun y : Hand F × ℕ => axisAt y.1 y.2) by circuit)
      Fixed.right _ r (fun i => (yard_line _).trans (l i))
  have g : Paid F y (fun i => invert (y i)) T := by
    apply pay_plant (.num 0) Fixed.left (.bit true) (show Fixed F
      (fun y : Ids × ℕ => y.1.2 y.2) by circuit) Fixed.right _ r
    intro i
    have e : (y i).1 ≤ smallRows (H i) (y i) := (Nat.le_add_left ..).trans (Nat.le_succ _)
    exact (Nat.cast_le.mpr e).trans ((fee (m i)).1.trans (l i))
  have a := (u.fst.pair (u.snd.pair (k.pair (u.fst.seq w)))).seq
    (pay_build H U y (fun i => back (H i)) m l)
  have d := PartialMove.paid (fun i => job (H i) (U i)) (dense H y)
  exact (u.fst.seq w).pair ((k.seq g).pair (a.seq (d.mono (fun i =>
    (min_le_left _ _).trans ((bill (m i)).trans (l i))))))

theorem pay_evidence (z : I → Extras) (d : I → Mem ℕ) :
    Paid F (fun i => (H i,U i,z i,d i))
      (fun i => package (H i) (U i) (z i) (d i)) T := by
  have u := Paid.input (F:=F) (a:=fun i => (H i,U i,z i,d i)) (T:=T)
  exact u.snd.fst.pair (u.snd.snd.fst.pair (u.snd.snd.snd.pair
    ((u.fst.pair u.snd.fst).seq (pay_samples H U l c m))))

end NR15.Tier.Deal.Mini
