import WLMI.PreparationBound
import WLMI.SetupHeight.Bounds

/-! # The chosen compiler has bounded setup operands -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace WLMI.Setup
open LV WLMI.Uniform Epilogue

/-- The same compiler has the stated quantitative guarantees and a
certificate of which solver was emitted in each dimension regime.
-/
def Routed (p : Compiler) (R : Resources) : Prop :=
  Equipped R ∧ ∀ r n, Route R r n (p.run (r,n)).1

/-- Keep a fixed resource record throughout preparation. -/
theorem prepared_for {R : Resources} (e : Equipped R) :
    ∃ (C d D k : ℕ) (p : Compiler),
      (∀ r n : ℕ, (p.run (r,n)).2 ≤ work k r n ∧
        Implements (p.run (r,n)).1 r n
          (budget C d (max 1 n) (max 1 r)) (D * max 1 n * (max 1 r)^3)) ∧
      SmallSetup p ∧ (∃ M e : ℕ, ∀ r n, SetupPeak p r n (M * (1+r+n)^e)) ∧
      Routed p R := by
  obtain ⟨s,⟨q,hq,b⟩,hs⟩ := initial.all e
  obtain ⟨k,bk⟩ := b.bound
  obtain ⟨l,bl⟩ := b.safe.bound
  let p := Start.setup.seq q
  have h (r n : ℕ) : (p.run (r,n)).2 ≤ work k r n ∧
      Implements (p.run (r,n)).1 r n (budget (meanCost R) (R.exponent+1) (max 1 n) (max 1 r))
        (worstCost R * max 1 n * (max 1 r)^3) := by
    have hi : (Start.setup.run (r,n)).1 = dimensions.data (r,n) := (Start.setup_ok r n).1
    change (Start.setup.run (r,n)).2 + (q.run (Start.setup.run (r,n)).1).2 ≤ work k r n ∧
      Implements (q.run (Start.setup.run (r,n)).1).1 r n _ _
    rw [hi]
    refine ⟨Nat.add_le_add (Start.setup_ok r n).2 (bk (r,n)),?_⟩
    erw [hq (r,n)]
    exact (hs (r,n)).1
  have s : SmallSetup p := by
    refine ⟨l,?_⟩
    intro r n
    refine SafeGen.seq.mpr ⟨(Start.setup_safe r n).mono (Nat.one_le_pow _ _ (by omega)),?_⟩
    rw [(Start.setup_ok r n).1]
    exact bl (r,n)
  refine ⟨meanCost R,R.exponent+1,worstCost R,k,p,h,s,s.polynomial (D:=8*charge k*k^k) ?_,e,?_⟩
  · intro r n
    exact ((h r n).1.trans (setup_bound k r n)).trans (budget_worst (by omega) _ _ _)
  · intro r n
    change Route R r n (q.run (Start.setup.run (r,n)).1).1
    have hi : (Start.setup.run (r,n)).1 = dimensions.data (r,n) := (Start.setup_ok r n).1
    rw [hi,hq (r,n)]
    exact (hs (r,n)).2

theorem prepared_height :
    ∃ (C d D k : ℕ) (p : Compiler),
      (∀ r n : ℕ, (p.run (r,n)).2 ≤ work k r n ∧
        Implements (p.run (r,n)).1 r n
          (budget C d (max 1 n) (max 1 r)) (D * max 1 n * (max 1 r)^3)) ∧
      SmallSetup p ∧ ∃ R, Routed p R := by
  obtain ⟨R,e⟩ := equip
  obtain ⟨C,d,D,k,p,h,s,g,v⟩ := prepared_for e
  exact ⟨C,d,D,k,p,h,s,R,v⟩

/-- The complete dimension compiler, including the initial scale scan,
satisfies the intermediate magnitude condition without any hypothesis
about the input, tape, or trial outcome. -/
theorem prepared_routed :
    ∃ (C d D k : ℕ) (p : Compiler),
      (∀ r n : ℕ, (p.run (r,n)).2 ≤ work k r n ∧
        Implements (p.run (r,n)).1 r n
          (budget C d (max 1 n) (max 1 r)) (D * max 1 n * (max 1 r)^3)) ∧
      SmallSetup p ∧ (∃ M e : ℕ, ∀ r n, SetupPeak p r n (M * (1+r+n)^e)) ∧
      ∃ R, Routed p R := by
  obtain ⟨R,e⟩ := equip
  obtain ⟨C,d,D,k,p,h,s,g,v⟩ := prepared_for e
  exact ⟨C,d,D,k,p,h,s,g,R,v⟩

theorem prepared_polynomial :
    ∃ (C d D k : ℕ) (p : Compiler),
      (∀ r n : ℕ, (p.run (r,n)).2 ≤ work k r n ∧
        Implements (p.run (r,n)).1 r n
          (budget C d (max 1 n) (max 1 r)) (D * max 1 n * (max 1 r)^3)) ∧
      SmallSetup p ∧ ∃ M e : ℕ, ∀ r n, SetupPeak p r n (M * (1+r+n)^e) := by
  obtain ⟨C,d,D,k,p,h,s,g,_⟩ := prepared_routed
  exact ⟨C,d,D,k,p,h,s,g⟩

end WLMI.Setup
