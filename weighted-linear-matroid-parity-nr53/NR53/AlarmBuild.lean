import NR53.AlarmShape
import NR53.AlarmMargin

/-! Start with no falling sources and no positive keys. The two trees are built from the physical prices, including a neutral slope-zero padding zone. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
variable {Q V : Bool → ℕ → ℤ} {B : Grid F}
variable {q : ℕ × ℕ} {v : ℤ} {V' : Axis}
variable {E : ℤ} {Y : Twin (Mem ℤ)} {p₀ : Mem ℤ}

def layout (m n h : ℕ) (Y : Twin (Mem ℤ)) := design m n (bound m n h Y)
def baseClocks (n : ℕ) (q : Mem ℤ) :=
  tab (0,0) n (fun j => (1,progress 0 (q j)))
def startClocks (m n : ℕ) (Y : Twin (Mem ℤ)) : Clocks :=
  (baseClocks n Y.2,baseClocks m Y.1)
def idle : Axis := fun _ _ => 0
def zeroKeys : Keys := (fun _ _ => 0,fun _ _ => 0)

def start (u : Plan) (P : Clocks) : Banks :=
  (beginAt (depth u true) (width u true) P.1,
   beginAt (depth u false) (width u false) P.2)

theorem start_ok (v : Sized u) : Both u P zeroKeys (start u P) := by
  intro b
  have r : side (start u P) b = beginAt (depth u b) (width u b) (side P b) := by
    cases b <;> rfl
  rw [r,v b]
  have t : side zeroKeys b = (fun _ _ => 0) := by cases b <;> rfl
  rw [t];exact begin_tracks

theorem initial_side :
    side (startClocks m n Y) b =
      baseClocks (sources (design m n E) (!b)) (side Y (!b)) := by cases b <;> rfl

theorem init_synced :
    Synced (design m n E) (startClocks m n Y) zeroKeys 0 (side Y) idle := by
  refine ⟨covers_design,fun _ _ _ => by unfold idle Rate;omega,⟨?_,?_⟩,?_,?_⟩
  · intro b j l
    rw [initial_side (E:=E),baseClocks,tab_in _ _ l]
    rfl
  · intro b j l _
    rw [initial_side (E:=E),baseClocks,tab_out _ _ l]
  · intro x _ e
    cases q : x.1 <;> simp [score,zeroKeys,side,q] at e
  · intro x _ e
    exact (show (0:ℤ) ≠ -1 by decide) e |>.elim

theorem bound_source (e : i < sources (layout m n h Y) b) :
    |side Y b i| + 2*(h:ℤ) < bound m n h Y := by
  apply bound_at
  cases b <;> exact e

theorem init_ceiling : Ceiling (layout m n h Y) 0 h (side Y) := by
  intro b i e
  change intercept 0 (side Y b i) + 2*(h:ℤ) < bound m n h Y
  simpa [intercept] using
    (add_le_add_left (le_abs_self (side Y b i)) (2*(h:ℤ))).trans_lt (bound_source e)

theorem init_room : Room (layout m n h Y) (startClocks m n Y) h := by
  intro b j _
  rw [initial_side (E:=bound m n h Y),baseClocks]
  change _ < bound m n h Y - _
  by_cases v : j < sources (layout m n h Y) (!b)
  · erw [tab_in _ _ v]
    have e := bound_source v
    have q := neg_le_abs (side Y (!b) j)
    simp only [progress,Nat.cast_zero];omega
  erw [tab_out _ _ (le_of_not_gt v)]
  simpa using (bound_pos (m:=m) (n:=n) (h:=h) (Y:=Y))

end NR53.Alarm
