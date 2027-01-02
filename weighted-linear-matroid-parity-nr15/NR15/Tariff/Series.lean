import NR15.Tariff.Total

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

theorem series (s : Setup p C f l) (h : Crown.Relates q f zs L)
    (x : Trail a a₁ L) (u : ∀ y ∈ zs, has p n y) :
    top p a + 4*potential p a₁ + Volume.fallen p L + Volume.lighter (atCut p l) L +
      Dawn.toll f zs ≤ top p a₁ + 4*potential p a +
      gives p C (elapsedAll zs) + (n+1)*2*elapsedAll zs := by
  induction h generalizing a a₁ with
  | nil =>
    cases x
    simp [gives,elapsedAll,Dawn.toll,Volume.lighter,Volume.fallen,Volume.formed,
      Volume.events,Volume.weigh,Volume.number,Ridge.reverse,losses]
  | @cons _ _ _ _ _ _ _ y ys L w r _ ih =>
    cases x with
    | cons e j =>
      have v := tick s w r e (u _ List.mem_cons_self)
      have b := ih j (fun _ a => u _ (List.mem_cons_of_mem _ a))
      have aa : elapsedAll (y::ys) = elapsed y + elapsedAll ys := rfl
      have bb : Dawn.toll f (y::ys) = Dawn.fee y f + Dawn.toll f ys := rfl
      have cc : Volume.lighter (atCut p l) (stroke w::L) =
          Volume.lighter (atCut p l) [stroke w] + Volume.lighter (atCut p l) L :=
        Volume.formed_append _ _ [_] _
      have dd : Volume.fallen p (stroke w::L) =
          Volume.fallen p [stroke w] + Volume.fallen p L := Volume.fallen_append _ [_] _
      rw [aa,bb,cc,dd,add_gives,Nat.mul_add]
      omega


end NR15.Balance
