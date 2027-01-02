import NR15.Root.JourneySelect

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [DecidableEq F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
  {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}
variable {u : I → ℕ} {A : Grid F} {z : Last.Answer} {m l n t : ℕ}

@[simp] theorem extra_same : extra I o a a = ∅ := by ext; simp

theorem Within.nil (w : Within K rank o a W ∅) (r : Slots.Weak rank a b)
    (h : Z ⊆ W) (q : Nonsingular K (next o a b Z)) : b = a :=
  extra_eq ((Subset.antisymm (w _ r _ h q) (empty_subset _)).trans extra_same.symm)

@[simp] theorem next_same : next o a a Z = namesOf Y Z := by
  rw [next_eq,extra_same,empty_union]

variable (s : Journey M rank o W U a l) (g : Slots.First rank o)
    (p₀ : Within (remaining M o a U) rank o a (W \ U) ∅)
    (w : Reading (remaining M o a U) χ (W \ U) u A)
    (v : Last.Correct A (sideOf χ (W \ U) u true) (sideOf χ (W \ U) u false) t z)
include s g p₀ w v

def took (W U : Finset I) (u : I → ℕ) (z : Last.Answer) (m : ℕ) :=
  U ∪ chosenUnits (W \ U) u z m

theorem Journey.units (b : m ≤ z.1.1) :
    Journey M rank o W (took W U u z m) a (l+m) := by
  induction m with
  | zero => simpa [took] using s
  | succ m ih =>
    let B := chosenUnits (W \ U) u z m
    let C := chosenUnits (W \ U) u z (m+1)
    have h : B ⊆ C := chosen_mono (Nat.le_succ _)
    have f := ih (Nat.le_of_succ_le b)
    obtain ⟨x,y⟩ := w.selected v (Nat.le_of_succ_le b)
    obtain ⟨x',y'⟩ := w.selected v b
    have r : Nonsingular (remaining M o a U) (next o a a B) := by rwa [next_same]
    have r' : Nonsingular (remaining M o a U) (next o a a C) := by rwa [next_same]
    have e : took W U u z (m+1) = took W U u z m ∪ (C \ B) := by
      change U ∪ C = U ∪ B ∪ _
      rw [union_assoc,union_sdiff_of_subset h]
    have t : C \ B ⊆ W \ took W U u z m := by
      intro i m
      obtain ⟨x,y⟩ := mem_sdiff.mp m
      obtain ⟨p,q⟩ := mem_sdiff.mp (chosen_sub x)
      exact mem_sdiff.mpr ⟨p,fun z => (mem_union.mp z).elim q y⟩
    have g₂ : (C \ B).card = 2 := by
      rw [card_sdiff_of_subset h]
      change B.card = _ at y
      change C.card = _ at y'
      omega
    have p : Disjoint U B := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (chosen_sub y)).2 x
    have q : Disjoint (U ∪ B) (C \ B) :=
      disjoint_left.mpr fun _ x y => (mem_sdiff.mp (t y)).2 x
    rw [e]
    refine f.step t g₂ ⟨.refl,(nested g .refl (s.regular g) r p q .refl).mpr ?_,?_⟩
    · rwa [union_sdiff_of_subset h]
    intro c r₀ d
    have e₀ := (nested g .refl (s.regular g) r p q r₀).mp d
    rw [union_sdiff_of_subset h] at e₀
    exact p₀.nil r₀ chosen_sub e₀

end NR15.Root.Board
