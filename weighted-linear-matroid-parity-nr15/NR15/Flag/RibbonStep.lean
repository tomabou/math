import NR15.Flag.RibbonLaw

/-! Verification on one probe. Only the pivot is needed as
input to the constant-size residual circuit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ribbon
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

open NR15.Flag.Rotor
variable {d : Bundle.Fringe.Input}

variable {x : Ribbon.Input F}
    (g : Set.InjOn (name x.1.1) (range (Bundle.count x.1.1)))
    (below : ∀ i < Bundle.count x.1.1, name x.1.1 i < n)
    (prev : x.1.1 = Fringe.old d) (lim : n ≤ Fringe.base d)
    (post : Set.InjOn (name (Fringe.finish d)) (range (Bundle.count (Fringe.finish d))))

variable {G H : Mem F} {back : Bool}
local notation "A" => (Ribbon.make x)
local notation "enabled₀" => (Script.marked (Ribbon.act F (Prod.fst x)))
local notation "key₀" => (keys (view (Prod.fst x)))
local notation "initial₀" => (ite (back = true) H G)
local notation "final₀" => (ite (back = true) G H)


theorem update (p : (info x).2.1 i ≠ 0 → Lane.rangeHit (info x) i)
    (M : Mem F) (v : F) :
    Lane.delta (info x) n 0 i M v = -((info x).2.1 i * v) := by
  have c : Lane.Current (info x) i := fun h => (h rfl).elim
  have q : Nat.log 2 (Lane.count (info x)+1) ≤ n := by
    change Nat.log 2 (0+1) ≤ n
    simp
  have w := Lane.add_delta (n:=n) (d:=M) (v:=v) (t:=0) (fun _ => 0) c p q
  rw [Roster.update,show Roster.weight (info x).1 i = 0 from rfl] at w
  simpa using w

include g
theorem step (pin : x.2.1 ∉ pool x.1.1 x.1.2)
    (fixing : ∀ i, i ∉ pool x.1.1 x.1.2 → G i = H i)
    (rate₀ : ∀ i j, located x.1.1 x.1.2 i j →
      x.2.2.1 j ≠ 0 → x.2.2.2.1 ≤ price x.1.1 j ∧ price x.1.1 j ≤ x.2.2.2.2)
    (push : ∀ i j, located x.1.1 x.1.2 i j →
      initial₀ i - x.2.2.1 j * G x.2.1 = final₀ i) :
    Rotor.works A n back G H := by
  refine Journal.verify ?_ ?_ ?_
  · intro m f i p
    obtain ⟨j,h⟩ := mem_pool.mp (marker.mp p)
    have r : Lane.rangeHit (info x) j ∨ (info x).2.1 j = 0 := by
      by_cases y : x.2.2.1 j = 0
      · exact Or.inr y
      left
      unfold Lane.rangeHit
      change x.2.2.2.1 ≤ Roster.rate (board (F:=F) (view x.1)) j ∧
        Roster.rate (board (F:=F) (view x.1)) j ≤ x.2.2.2.2
      rw [fee (P:=x.1) g h]; exact rate₀ i j h y
    have a : m x.2.1 = G x.2.1 := f _ fun q => pin (marker.mp q)
    change G i + Journal.signed back (Lane.delta (info x) n 0 (key₀ i) _
      (m x.2.1)) = H i
    rw [(reads (P:=x.1) (F:=F) g h).1,update (fun y => r.resolve_right y),a]
    have t := push i j h
    cases back
    · exact (sub_eq_add_neg _ _).symm.trans t
    change G i + -(-(x.2.2.1 j * G x.2.1)) = H i
    rw [neg_neg]
    exact (eq_sub_iff_add_eq.mp t.symm)
  · intro i p _
    exact fixing i (mt marker.mpr p)
  intro _ m _ j q
  change j ∈ Numerical.Choice.keys (Numerical.Choice.all 0) at q
  simp [Numerical.Choice.all_keys] at q

end NR15.Flag.Ribbon

