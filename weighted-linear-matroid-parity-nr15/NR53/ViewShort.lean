import NR53.ViewAdapter

/-! Only the coefficient and remaining length enter the shift computation. Reapply the ranked machine to these inputs, charging its actual time on them. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ}

def shortLane (x : Cabinet F) (n : ℕ) (base : Mem ℕ) : LaneInput F :=
  (setup x n (logFactor n),litData (hopBack x).1.1,base,
    (hopBack x).1.1.1.2,shortPile (topValues x) n,elapsed x)

def shortInput (x : Cabinet F) (n : ℕ) (base : Mem ℕ) (d : Alarm.Record)
    (z : Carried F) : SwingInput F :=
  ((z.1,litData (hopBack x).1.1,base,(hopBack x).1.1.1.2,
    shortPile (topValues x) n,elapsed x),d,z.2)

theorem short_lane_eq (x : Cabinet F) (n : ℕ) (base : Mem ℕ) :
    instructions (shortLane x n base) = instructions (laneInput x n base) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  change tab (0,0) n (shiftCell (setup x n (logFactor n)) (hopBack x).1.1.1.2
    (shortPile (topValues x) n) (elapsed x)) i =
    tab (0,0) n (shiftCell (setup x n (logFactor n)) (hopBack x).1.1.1.2
    x.2 (elapsed x)) i
  by_cases h : i < n
  · rw [tab_in _ _ h,tab_in _ _ h]
    unfold shiftCell releasedCoeff shortPile
    rw [tab_in _ _ h]
    rfl
  · rw [tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]

open Skew.Hubs
variable {π : Alarm.Plan}
structure ShortScan (g : UnitScan F) (ρ : Fin n → ℕ) (base : Mem ℕ)
    (z : Carried F) (d : Alarm.Record) (v : Delayed.Desk F w.peel.Tops (Fin n))
    (z' : Carried F) (k t : ℕ) : Prop where
  run : Returns g.step (shortInput x n base d z) z' t
  visit : w.VisitCost g.ranked g.B ρ v d k
  map : z'.1 = setup (hopBack x) n (logFactor n)
  last : t ≤ k + stepFee g n ((x.1.1.1.1.1.2+1)*(n+1))
  later : ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
    y.Initialized (w.nextOrder y v) base z' ∧ t ≤ k + stepFee g n (ratePairs n x)

theorem short_run (g₁ : UnitScan F) (h : w.Initialized ρ base z)
    (o : w.Conforms base) (e : Output π x d) :
    ∃ v z' k t, w.ShortScan g₁ ρ base z d v z' k t := by
  let l := shortLane x n base
  let l₀ := laneInput x n base
  let d₀ := shortInput x n base d z
  let p := awardAt x n base
  have f : d₀.1 = l := by
    simp only [d₀,shortInput,h.map];rfl
  obtain ⟨Z,y⟩ := Initialized.prepare w h (w.priority_rule o) (w.lane_shifts base)
  obtain ⟨V,_⟩ := visible_resolution w.afterHubs
  obtain ⟨u,v,a,b,j,t,r,k,q⟩ := g₁.second w e y V
  obtain ⟨⟨s,m⟩,⟨s₁,s₂,s₃⟩,_⟩ := g₁.first l
  obtain ⟨⟨z',l'⟩,⟨g,h',b'⟩,_⟩ := g₁.third (carryInput x n p a)
  change s = instructions l at s₂
  rw [short_lane_eq] at s₂
  change z' = carryNext (carryInput x n p a) at h'
  subst s z'
  refine ⟨v,carryNext (carryInput x n p a),k,m+(k+l'),?_,⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,w.flags_halved,q⟩,
    congrArg Prod.fst (w.carried_eq y q),step_fee s₃ b' (w.last_carried_price y q),?_⟩
  · have a₁ : Returns g₁.lane d₀.1 (instructions l₀) m := by rw [f];exact s₁
    have a₂ : Returns g₁.ranked (unpackRank d₀ (instructions l₀)) a k := by
      rw [unpackRank,f]
      exact q.result
    have a₃ : Returns g₁.transfer (unpackCarry d₀ (instructions l₀) a)
        (carryNext (carryInput x n p a)) l' := by
      rw [unpackCarry,f]
      exact g
    exact swing_run a₁ a₂ a₃
  intro y'
  exact ⟨Carries.initialized w y' (w.carried y y' q) (w.award_inherit y' base),
    step_fee s₃ b' (w.carried_price y y' q)⟩

end NR53.Front.Look
