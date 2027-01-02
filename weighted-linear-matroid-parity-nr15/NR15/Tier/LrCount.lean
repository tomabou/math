import NR15.Tier.RcHeaders
import NR15.Tier.SyCircuit
import NR53.Magnitude
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H Q : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}


theorem size_eq (n : ℕ) (κ : Replace.Packet F) (k : ℕ) :
    size n κ k = (enumerate (places κ k) n).1 := by
  have w : (region n κ k).image Fin.val =
      (range n).filter fun i => places κ k i := by
    ext i
    rw [mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨j,e,rfl⟩
      exact ⟨j.isLt,(mem_filter.mp e).2⟩
    rintro ⟨j,e⟩
    exact ⟨⟨i,j⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  have p := (Compact.built (places κ k) n).size
  change (enumerate (places κ k) n).1 = #((range n).filter fun i => places κ k i) at p
  rw [p,← w,card_image_of_injective _ Fin.val_injective]
  rfl

theorem pay_level (q : Budget S) (r : Paid F α k₀ S)
    (t : ∀ i, (logFactor (k₀ i - 2):ℝ) ≤ S i) :
    Paid F α (fun i => Nat.log 2 (k₀ i)) S := by
  let h := fun i => k₀ i - 2
  have g : Fixed F (fun k : ℕ => ((k-2:ℕ):ℤ)) := by wireStep
  have e := (r.thenFixed g q).seq (paid_log F h q t)
  have a : Fixed F (fun x : ℕ × ℕ => if decide (x.1 < 2) then 0 else x.2) := by wireStep
  refine ((r.pair e).thenFixed a q).congr ?_
  intro i
  dsimp only [h]
  by_cases b : k₀ i < 2
  · simp [b,Nat.log_of_lt b]
  simp [b,logFactor,Nat.sub_add_cancel (Nat.le_of_not_lt b)]

abbrev Column (F : Type) := ((ℕ × Replace.Packet F) × Mem Bool) × ℕ

theorem pay_cell (z : ι → Column F) (q : Budget S)
    (u : ∀ i, ((z i).1.1.1:ℝ) ≤ S i)
    (v : ∀ i, (logFactor (z i).1.1.1:ℝ) ≤ S i) :
    Paid F z (fun i => (mentioned (z i).1.1.1 (z i).1.1.2 (z i).1.2 (z i).2,
      level (z i).1.1.1 (z i).1.1.2 (z i).2)) S := by
  have y := Fixed.var (F:=F) (X:=Column F)
  have p : Fixed F (fun s : Column F × ℕ => places s.1.1.1.2 s.1.2 s.2) := by wireStep
  have r : Fixed F (fun s : Column F × ℕ => s.1.1.2 s.2 && places s.1.1.1.2 s.1.2 s.2) :=
    by wireStep
  have b := y.fst.fst.fst.enumerate p z q u
  have l := y.fst.fst.fst.enumerate r z q u
  have g : Fixed F (fun i : Ids => decide (0 < i.1)) := by wireStep
  refine (l.thenFixed g q).pair ?_
  have c : Paid F z (fun i => size (z i).1.1.1 (z i).1.1.2 (z i).2) S :=
    b.fst.congr (fun i => (size_eq (z i).1.1.1 (z i).1.1.2 (z i).2).symm)
  exact pay_level q c (fun i =>
    (Nat.cast_le.mpr (logFactor_mono ((Nat.sub_le _ _).trans size_le))).trans (v i))

end NR15.Spur

