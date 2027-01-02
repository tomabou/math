import NR15.Tariff.Frame

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Balance

open NR53 NR53.Front NR53.Phys NR53.Repair NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR15.Ridge NR15.Mouth NR15.Descent NR15.Handoff Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b d h k l H N R t u : ℕ}
  {p : Scale} {S E C U V : Set (Fin n)} {i j m : Fin n}
  {a a₀ a₁ a₂ : Deck F n} {f : Mem Bool} {z z' : Cabinet F}
  {g g' : Fin n → Fin n} {χ : Fin n → Bool} {L L₁ L₂ : List (Stroke F n)}
  {Y : Type} {q : Fin n → Y} {G D : Matrix (Fin n) (Fin n) F}
  {X₀ K : Type} [Fintype X₀] [Fintype K] {B : Family F (Fin n) X₀} {A : Hubs B K}
  {P : K → FamilyOut F (Fin n)} {w : Look A z P} {e : Stroke F n}
  {π σ : Fin n → ℤ}
variable {δ μ : Fin n → ℕ} {φ : Set (Fin n) → ℕ}
variable {zs : List (Cabinet F)} {v : Grid F} {G₀ G₁ G₂ : Matrix (Fin n) (Fin n) F}

def elapsedAll (zs : List (Cabinet F)) := (zs.map elapsed).sum

theorem clock (r : Dawn.Foot q f z z' D G zs) :
    elapsedAll zs = leftTime z ∧ (∀ y ∈ zs, has p n z → has p n y) ∧
      (0 < leftTime z → Tide.price z f ≤ Dawn.toll f zs) := by
  induction r with
  | stop _ h => simp [elapsedAll,h]
  | @step _ _ _ _ _ _ _ z z₁ _ _ l w _ _ ih =>
    refine ⟨?_,?_,?_⟩
    · change elapsed z + elapsedAll l = _
      rw [ih.1,Look.spent]
      have := w.le
      omega
    · exact List.forall_mem_cons.mpr ⟨id,fun y t => ih.2.1 y t⟩
    · intro _
      rw [Dawn.toll,List.map_cons,List.sum_cons,Dawn.fee]
      omega

theorem open_work (w : Look A z P) (a : n ≤ p.1.1) (h : has p n z) :
    Dawn.openingWork z ≤ Volume.weigh p (stroke w).fall := by
  unfold Dawn.openingWork Volume.weigh
  rw [h.1]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only
  split
  next t =>
    have r : Ridge.release w i := (w.flags i).mp t.2
    have e : (stroke w).fall i = 1 := ite_eq_left r
    rw [e,Nat.mul_one,Mouth.value,ite_eq_left t.1]
    omega
  exact Nat.zero_le _

theorem shapes (w : Look A z P) (v : Dune.Placed q f z A P)
    (r : Setup p C f l) (h : has p n z) :
    Dawn.fee z f ≤ (n+1)*2 + (loss p C (stroke w).left.pin + loss p C (stroke w).right.pin) +
      Volume.weigh p (stroke w).fall := by
  have y := open_work w r.wide h
  have a : Tide.price z f ≤ n+1+loss p C (stroke w).left.pin := tariff r v h
  have b : Tide.price (hopBack z) f ≤ n+1+loss p C (stroke w).right.pin :=
    tariff r (v.next w) h
  unfold Dawn.fee
  omega


end NR15.Balance
