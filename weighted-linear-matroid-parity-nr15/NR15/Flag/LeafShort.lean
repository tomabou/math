import NR15.Flag.LeafUnit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}


open Scope

def fullHeads (n : ℕ) (x : Cabinet F) : Tops F :=
  tab (0,0) (n+n) (fun i => if i < n then topValues x i else ((x.2 (i-n)).2.1,0))

def shortTop_layer (a : ℕ × F) (d : ℕ) : Pile F :=
  (a.1,d,fun _ => (0,0,a.2,((0,0),(fun _ => 0),(fun _ _ => 0),fun _ => 0),0,0,0))

def shortPile_layer (t : Tops F) (n : ℕ) : Mem (Pile F) :=
  tab (blankPile F) n (fun i => shortTop_layer (t i) (t (i+n)).1)

theorem short_depth (x : Cabinet F) (j : Fin n) :
    (shortPile_layer (fullHeads n x) n j.val).2.1 = (x.2 j.val).2.1 := by
  have b := j.isLt
  simp only [shortPile_layer,shortTop_layer,fullHeads,tab_in _ _ b,
    tab_in _ _ (show j.val+n<n+n by omega),ite_eq_right (show ¬j.val+n<n by omega),
    Nat.add_sub_cancel]

theorem fixed_short_layer {a : X → ℕ × F} {b : X → ℕ} (h : Fixed F a) (k : Fixed F b) :
    Fixed F (fun x => shortTop_layer (a x) (b x)) := by
  have q := Fixed.num (X:=X) (F:=F) 0
  have l := Fixed.lit (X:=X) (0:F)
  have d := (q.pair q).pair (q.empty.pair (l.empty.empty.pair l.empty))
  have g := q.pair (q.pair l)
  exact h.fst.pair (k.pair ((q.pair (q.pair (h.snd.pair (d.pair g)))).empty))


def expandStep_layer (a : WorkArg F) : SwingInput F :=
  wireUp a (shortPile_layer a.1.1.1.2.2.1 (popSize a))


theorem expand_program_layer (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (WorkArg F) (SwingInput F)) (C : ℕ), ∀ a,
      (p.run a).1 = expandStep_layer a ∧ (p.run a).2 ≤ C*(popSize a+1) := by
  let T := fun a : WorkArg F => (popSize a:ℝ)+1
  have b : Budget T := fun _ => by simp [T]
  have h := Fixed.var (F:=F) (X:=WorkArg F)
  have q : Fixed F (popSize (F:=F)) := h.fst.fst.fst.fst.fst.snd.fst.fst
  have r := Fixed.var (F:=F) (X:=WorkArg F × ℕ)
  have d := fixed_short_layer (r.fst.fst.fst.fst.snd.snd.fst.get r.snd)
    ((r.fst.fst.fst.fst.snd.snd.fst.get (r.snd.inc (r.fst.fst.fst.fst.fst.fst.snd.fst.fst))).fst)
  have l := q.payTab blank_cost d (fun i => i) b (fun _ => by simp [T])
  obtain ⟨p,C,v⟩ := (Paid.input.pair l).thenFixed fixed_wireUp b
  refine ⟨p,C,fun a => ⟨(v a).1,?_⟩⟩
  exact_mod_cast (show ((p.run a).2:ℝ) ≤ C*((popSize a:ℝ)+1) from (v a).2)

open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ}

def shortLane_layer (x : Cabinet F) (n : ℕ) (base : Mem ℕ) : LaneInput F :=
  (setup x n (logFactor n),litData (hopBack x).1.1,base,
    (hopBack x).1.1.1.2,shortPile_layer (fullHeads n x) n,elapsed x)

def shortInput_layer (x : Cabinet F) (n : ℕ) (base : Mem ℕ) (d : Alarm.Record)
    (z : Carried F) : SwingInput F :=
  ((z.1,litData (hopBack x).1.1,base,(hopBack x).1.1.1.2,
    shortPile_layer (fullHeads n x) n,elapsed x),d,z.2)


include w in
theorem short_lane_eq_layer (base : Mem ℕ) :
    fullInstructions (shortLane_layer x n base) = fullInstructions (laneInput x n base) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · let c := setup x n (logFactor n)
    let p := tab 0 n (stageKey c)
    let y := (litData (hopBack x).1.1).2.1
    funext i
    by_cases h : i < n
    · let j : Fin n := ⟨i,h⟩
      have a : p i = (w.guide.stage.pin j).val := (tab_in _ _ h).trans (w.lane_head j (logFactor n))
      have b : y i = (w.peel.pin j).val := w.lane_child j
      let g := shortPile_layer (fullHeads n x) n
      have d : (g (p i)).1 = (x.2 (p i)).1 := by
        rw [a]
        have h₀ := (w.guide.stage.pin j).isLt
        simp only [g,shortPile_layer,tab_in _ _ h₀,shortTop_layer,fullHeads,
          tab_in _ _ (h₀.trans_le (Nat.le_add_right n n)),ite_eq_left h₀,topValues]
      have q : (g (y i)).2.1 = (x.2 (y i)).2.1 := by rw [b]; exact short_depth x _
      have r : c.2.2.1 = n := rfl
      dsimp only [fullInstructions,shortLane_layer,laneInput,fullFlags]
      change tab _ n _ i = tab _ n _ i
      rw [tab_in _ _ h,tab_in _ _ h]
      let z := fun h t : ℕ =>
        if lightFlags c (litData (hopBack x).1.1) i then true else
          !wideAt c.1 i && Reserve.oldAt c.1 (p i) &&
            decide (0 < h) && decide (h = elapsed x) &&
            decide (1 < tally n p (p i)) && decide (t = 1)
      exact congrArg₂ z d q
    dsimp only [fullInstructions,shortLane_layer,laneInput,fullFlags]
    change tab _ n _ i = tab _ n _ i
    rw [tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]
  funext i
  change tab (0,0) n (shiftCell (setup x n (logFactor n)) (hopBack x).1.1.1.2
    (shortPile_layer (fullHeads n x) n) (elapsed x)) i =
    tab (0,0) n (shiftCell (setup x n (logFactor n)) (hopBack x).1.1.1.2
    x.2 (elapsed x)) i
  by_cases h : i < n
  · rw [tab_in _ _ h,tab_in _ _ h]
    unfold shiftCell releasedCoeff shortPile_layer
    rw [tab_in _ _ h]
    simp only [fullHeads,tab_in _ _ (h.trans_le (Nat.le_add_right n n)),ite_eq_left h]
    rfl
  · rw [tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]

open Skew.Hubs
variable {π : Alarm.Plan}
structure LayerShortScan (g : LayerUnitScan F) (ρ : Fin n → ℕ) (base : Mem ℕ)
    (z : Carried F) (d : Alarm.Record) (v : Delayed.Desk F w.peel.Tops (Fin n))
    (z' : Carried F) (k t : ℕ) : Prop where
  run : Returns g.step (shortInput_layer x n base d z) z' t
  visit : w.CheckedCost g.ranked g.B ρ v d k
  map : z'.1 = setup (hopBack x) n (logFactor n)
  last : t ≤ k + stepFee_layer g n ((x.1.1.1.1.1.2+1)*(n+1))
  later : ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
    y.Initialized (w.nextOrder y v) base z' ∧ t ≤ k + stepFee_layer g n (ratePairs n x)

theorem short_run_layer (g₁ : LayerUnitScan F) (h : w.Initialized ρ base z)
    (o : w.FitsOrder base) (e : Output π x d) :
    ∃ v z' k t, w.LayerShortScan g₁ ρ base z d v z' k t := by
  let l := shortLane_layer x n base
  let l₀ := laneInput x n base
  let d₀ := shortInput_layer x n base d z
  let p := awardAt x n base
  have f : d₀.1 = l := by
    simp only [d₀,shortInput_layer,h.map];rfl
  obtain ⟨Z,y⟩ := Initialized.prepare w h (w.full_priority o) (w.lane_shifts base)
  obtain ⟨V,_⟩ := visible_resolution w.afterHubs
  obtain ⟨u,v,a,b,j,t,r,k,q⟩ := g₁.second w e y V
  obtain ⟨⟨s,m⟩,⟨s₁,s₂,s₃⟩,_⟩ := g₁.first l
  obtain ⟨⟨z',l'⟩,⟨g,h',b'⟩,_⟩ := g₁.third (carryInput x n p a)
  change s = fullInstructions l at s₂
  rw [w.short_lane_eq_layer] at s₂
  change z' = carryNext (carryInput x n p a) at h'
  subst s z'
  refine ⟨v,carryNext (carryInput x n p a),k,m+(k+l'),?_,⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,rfl,q⟩,
    congrArg Prod.fst (w.carried_eq y q),step_fee_layer s₃ b' (w.last_carried_price y q),?_⟩
  · have a₁ : Returns g₁.lane d₀.1 (fullInstructions l₀) m := by rw [f];exact s₁
    have a₂ : Returns g₁.ranked (unpackRank d₀ (fullInstructions l₀)) a k := by
      rw [unpackRank,f]
      exact q.result
    have a₃ : Returns g₁.transfer (unpackCarry d₀ (fullInstructions l₀) a)
        (carryNext (carryInput x n p a)) l' := by
      rw [unpackCarry,f]
      exact g
    exact swing_run a₁ a₂ a₃
  intro y'
  exact ⟨Carries.initialized w y' (w.carried y y' q) (w.award_inherit y' base),
    step_fee_layer s₃ b' (w.carried_price y y' q)⟩

end NR53.Front.Look

