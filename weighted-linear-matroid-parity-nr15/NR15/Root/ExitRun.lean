import NR15.Root.ExitDone
import NR15.Root.ExitFee

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Exit
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}



variable {z₀ : Last.Answer} {d : Bool} {V : Finset I}
    (r : Record M W U o a rank γ id v y₀)

variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {C : ℝ} {J₂ : Job F (Last.Request F) Last.Answer}
    (basis : Fare.Basis N Q₀ R g G H₁ ε) (settings : Phase.Settings N R g ε v H₀)
    (service : Last.Sound J₂ ε C) (vol : Tax.Volume R g o a s₀ W₀)
    (pr : Phase.Progress M W U V o a c rank γ id v N R g ε H₀ s₀ thin sum bill)
    (units : W.card ≤ R)
    (close : s₀.1.1.1 < g → Board.Within (remaining M o a U) rank o a (W \ U) ∅)

include settings service pr units close
set_option maxHeartbeats 1000000 in
theorem run (δ : 0 < ε) :
    ∃ z t, Done M W o rank id g a z ∧ (job δ J₂).Runs ((v,g),s₀.1) z t ∧
      (t:ℝ) ≤ fee v s₀.1.1 s₀.1.2 ε N + C * (R:ℝ)^(2+ε) * Real.sqrt (g+1) := by
  let y := s₀.1.1
  let r := pr.cur.toRecord
  let D := s₀.1.2
  let A := Port.base (clearGrid v D y)
  obtain ⟨z,n,u,s,x⟩ := service A (lists r true) (lists r false) (sides r)
    (Nat.sub_le g y.1) settings.bound.cap ((count r).trans units)
    (show 1 ≤ R by have := settings.lim.ample;omega)
  let t := fee v y D ε N + n
  have p₀ : 0 < t := by unfold t fee;omega
  have budget : (t:ℝ) ≤ fee v y D ε N + C * (R:ℝ)^(2+ε) * Real.sqrt (g+1) := by
    unfold t;rw [Nat.cast_add];exact add_le_add_right x _
  by_cases h : y.1 < g
  · refine ⟨_,_,done r pr.cur.display h (close h) s,?_,budget⟩
    change (if decide (y.1 < g) then (last δ J₂).Runs ((v,g),s₀.1) (restore y z) t else (restore y z=y ∧ 0<t))
    rw [if_pos (decide_eq_true h)]
    have q := settings.room
    have e := settings.bound.cap
    have f := settings.bound.room
    have l := s.count
    refine ⟨(((v,g),s₀.1),clearGrid v D y),⟨rfl,clear_runs (G₀:=0) δ r.lot_le (by simp)
      (show clearFee v 0 0 false y D ε ≤ t by unfold t fee;omega)⟩,_,⟨rfl,?_⟩,?_,?_⟩
    · change total v+1 ≤ t
      unfold t fee;omega
    · exact (prepare (((v,g),s₀.1),clearGrid v D y),z)
    refine ⟨⟨rfl,J₂.mono u (Nat.le_add_left ..)⟩,_,⟨rfl,p₀⟩,rfl,?_⟩
    change z.1.1+1 ≤ t
    unfold t fee;omega
  refine ⟨y,t,⟨U,r.trace,pr.capNow,fun h' => (h h').elim,r.current⟩,?_,budget⟩
  change (if decide (y.1 < g) then (last δ J₂).Runs ((v,g),s₀.1) y t else (y=y ∧ 0<t))
  rw [if_neg (by simpa using h)]
  exact ⟨rfl,p₀⟩

end NR15.Root.Board.Exit
