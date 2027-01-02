import NR15.Tier.VaSurface
import NR15.Tier.SliceSame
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


theorem fits (d : Cell F) : smallRows d.x (clock d.x d.X) ≤ rack d.x := by
  obtain ⟨E,V,_,_,_,T,D,g,M,c,_⟩ := d.shelved
  have b := d.site.wire_bound c
  have t : (clock d.x d.X).1 ≤ (slots d.x).1 := tick_count d.site
  unfold smallRows rack
  omega

theorem bill {t : Ids} (h : smallRows x t ≤ rack x) :
    wideTime (9/4+1/4) (smallRows x t) (smallCols x t) ≤ yard x := by
  have y : 0 < smallRows x t := Nat.succ_pos _
  have v : (smallRows x t:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr y)
  rw [wideTime,show (9/4+1/4:ℝ)-1 = 1/2+1 by norm_num,Real.rpow_add_one v,
    yard,Panel.rate,smallCols,Nat.cast_add,mul_comm _ (_ ^ (1/2:ℝ)),mul_assoc]
  have w : (smallRows x t:ℝ) ≤ rack x := Nat.cast_le.mpr h
  refine mul_le_mul (Real.rpow_le_rpow (by positivity) w (by norm_num)) ?_ (by positivity) (by positivity)
  exact mul_le_mul (w.trans (le_add_of_nonneg_left (by positivity)))
    (by gcongr) (by positivity) (by positivity)

theorem fee {t : Ids} (h : smallRows x t ≤ rack x) :
    (smallRows x t:ℝ) ≤ yard x ∧ (smallCols x t:ℝ) ≤ yard x ∧
    (smallRows x t:ℝ) * smallCols x t ≤ yard x :=
  room x h (Nat.add_le_add_left h _)

variable {I : Type*} {T : I → ℝ}
  (H : I → Hand F) (U : I → Offer F) (t : I → Ids) (b : I → Mem ℕ)
  (v : ∀ i, smallRows (H i) (t i) ≤ rack (H i)) (l : ∀ i, yard (H i) ≤ T i)
  (c : ∀ i, ((Deal.file (H i)).1:ℝ) ≤ T i)

theorem pay_vector (w : I → Mem F) (u : Budget T)
    (a : ∀ i, (↑(2*pairs (H i):ℕ):ℝ) ≤ T i) :
    Paid F (fun i => (H i,w i)) (fun i => vector (H i) (w i)) T :=
  Fixed.payTab (show Fixed F (fun y : Hand F × Mem F => 2*pairs y.1) by circuit)
    (.lit 0) (show Fixed F (fun y : (Hand F × Mem F) × ℕ =>
      y.1.2 (axisAt y.1.1 y.2)) by circuit) _ u a

theorem pay_side (w : I → PartialMove.Side F) (u : Budget T)
    (a : ∀ i, (↑(2*pairs (H i):ℕ):ℝ) ≤ T i) :
    Paid F (fun i => (H i,b i,w i)) (fun i => scaledSide (H i) (b i) (w i)) T := by
  let z := fun i => (H i,b i,w i)
  have p := Paid.input (F:=F) (a:=z) (T:=T)
  have h : Fixed F (fun y : Hand F × Mem ℕ × PartialMove.Side F => y.2.1 y.2.2.1) := by circuit
  exact (h.paid z u).pair (((p.fst.pair p.snd.snd.snd.fst).seq
      (pay_vector H _ u a)).pair ((p.fst.pair p.snd.snd.snd.snd).seq (pay_vector H _ u a)))

theorem pay_crop (w : I → Op F) (u : Budget T)
    (a : ∀ i, (↑(2*pairs (H i):ℕ):ℝ) ≤ T i) :
    Paid F (fun i => (H i,b i,w i)) (fun i => crop (H i) (b i) (w i)) T := by
  have p := Paid.input (F:=F) (a:=fun i => (H i,b i,w i)) (T:=T)
  exact ((p.fst.pair (p.snd.fst.pair p.snd.snd.fst)).seq (pay_side H b _ u a)).pair
    ((p.fst.pair (p.snd.fst.pair p.snd.snd.snd)).seq (pay_side H b _ u a))

end NR15.Tier.Deal.Mini
