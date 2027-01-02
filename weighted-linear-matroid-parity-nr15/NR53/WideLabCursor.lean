import NR53.WideLabDirectory
import NR53.WideLabSurvey
import NR53.ProjectTotal
import NR53.UncutInherit

/-! Extending a local clock suffix agrees with appending one timestamp. A correction stored for an occurrence has a length-zero view when its coefficient vanishes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive.Wide
open Finset Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
variable {i j k l n t σ : ℕ} {G G₀ Z : Mem (Pile F)}
variable {u m h : ℕ} {q : Times} {z : Mem (Data F)} {g g₀ g' : Pile F}
  {p : Path F} {a : Rows F}
variable {A : Mem (Event F)} {e : Event F}

section
variable {b : Block F}

theorem row_snoc (w : l ≤ q.1) (t σ : ℕ) :
    partialRow (snoc q (t,σ)) l = snoc (partialRow q l) (t,σ) := by
  refine Prod.ext ?_ ?_
  · change q.1+1-l = q.1-l+1
    omega
  funext k
  change store q.2 q.1 (t,σ) (l+k) = store _ (q.1-l) (t,σ) k
  by_cases e : k = q.1-l
  · simp only [store,ite_eq_left e,ite_eq_left (show l+k = q.1 by omega)]
  simp only [store,ite_eq_right e,ite_eq_right (show l+k ≠ q.1 by omega)]
  rfl

theorem segment_snoc (h : pushes (A σ) b.1.2)
    (l : b.2.1.2 ≤ ((survey A σ).1.2 b.1.2).1) :
    segment (survey A (σ+1)) b =
      snoc (segment (survey A σ) b) ((survey A σ).1.1,σ) := by
  rw [segment,next_clock,ite_eq_left h]
  exact row_snoc l _ _

theorem segment_same (h : ¬pushes (A σ) b.1.2) :
    segment (survey A (σ+1)) b = segment (survey A σ) b := by
  rw [segment,next_clock,ite_eq_right h]
  rfl

theorem delta_entry (e : σ < m) (h : k < (A σ).2.1)
    (o : b.2.2.2 = (survey A σ).2.1.1+k)
    (v : b.2.2.1 = ((A σ).2.2 k).2.2.2.1) :
    Sees (coefficient b) (survey A m).2.1 (singleValue b.2.2.1) := by
  refine Sees.weaken ?_ (delta_prefix A (show σ+1 ≤ m from e))
  have a := (next_dots A σ).2.2
  have u : (survey A σ).2.1.1+k < (survey A (σ+1)).2.1.1 :=
    a.position (i:=k) h
  have y := a.2.2 k h
  change (survey A (σ+1)).2.1.2 ((survey A σ).2.1.1+k) = dot (A σ) k at y
  rw [coefficient,o]
  by_cases z : b.2.2.1 = 0
  · have t : (singleValue b.2.2.1).1 = 0 := by simp [singleValue,update,z,empty,nil]
    refine ⟨?_,rfl,fun j p => (Nat.not_lt_zero j (p.trans_eq t)).elim⟩
    change (survey A σ).2.1.1+k+(singleValue b.2.2.1).1 ≤ _
    rw [t,Nat.add_zero]
    exact u.le
  have t : (singleValue b.2.2.1).1 = 1 := by simp [singleValue,update,z,change,snoc,empty,nil]
  refine ⟨?_,rfl,?_⟩
  · change (survey A σ).2.1.1+k+(singleValue b.2.2.1).1 ≤ _
    rw [t]
    exact u
  intro i r
  have hi : i = 0 := by rw [t] at r;omega
  subst i
  simp only [Nat.add_zero,y,dot,← v,singleValue,update,ite_eq_right z,change]
  simp [empty,nil,running,snoc,store]

end

/-! The sparse clock trigger is exactly the physical group test. An axis already growing remains growing and its new key is the outgoing pivot of the interval. -/
section
variable {x : Cabinet F} {prev : Mem Bool}

section

structure Physical (x : Cabinet F) (n : ℕ) : Prop where
  size : length x = n
  positive : 0 < elapsed x
  bounded : ∀ i < n, dest x i < n
  after : ∀ i < n, flags x i = true → (hopBack x).1.1.1.1.2.1 i = dest x i

open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}

theorem physical (w : Look R x P) : Physical x n := by
  refine ⟨w.state.root.data.length,w.pos,fun i l => ?_,fun i l h => ?_⟩
  · exact (w.pin ⟨i,l⟩).trans_lt (w.guide.stage.pin ⟨i,l⟩).isLt
  let j := (⟨i,l⟩ : Fin n)
  exact (w.next.root.data.hub j).trans ((congrArg Fin.val
    (not_popped w j ((w.grows_iff j).mp h))).trans (w.pin j).symm)

theorem remains (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (i : ℕ) (l : i < n) (h : flags x i = true) :
    flags (hopBack x) i = true :=
  (v.grows_iff ⟨i,l⟩).mpr (w.grows v _ ((w.grows_iff ⟨i,l⟩).mp h))

theorem changed_hot (h : changeAt x i) : flags x i = true := by
  by_contra a
  change ¬wideAt (contact x) i = true at a
  simp only [changeAt,dest,pinAt,factorAt,ite_eq_right a,ne_eq,not_true_eq_false,or_self] at h

theorem mark_true (e : Event F) (k : ℕ) :
    (mark e k).1 = true ↔ (e.2.2 k).1 = true ∧
      (e.1.2.2.1 (e.2.2 k).2.1 ≠ (e.2.2 k).2.2.1 ∨ (e.2.2 k).2.2.2.1 ≠ 0) := by
  simp only [mark]
  split_ifs <;> simp_all

theorem Shows.trigger (d : Shows x n prev e) (p : ℕ) :
    pushes e p ↔ ∃ i < n, changeAt x i ∧ dest x i = p := by
  constructor
  · rintro ⟨k,l,q,y⟩
    obtain ⟨c,z⟩ := (mark_true e k).mp q
    obtain ⟨a,_,b,f,_⟩ := d.listed k l c
    rw [d.packet,b,f] at z
    exact ⟨_,a,z,b.symm.trans y⟩
  rintro ⟨i,l,q,rfl⟩
  obtain ⟨k,u,h,rfl⟩ := d.cover i l (changed_hot q) (Or.inr q)
  obtain ⟨_,_,b,f,_⟩ := d.listed k u h
  refine ⟨k,u,(mark_true e k).mpr ⟨h,?_⟩,b⟩
  rw [d.packet,b,f]
  exact q

theorem triggered (d : Shows x n prev e) (v : Physical x n) (u : i < n) :
    blocked x.1.1.1.1 (contact x) (dest x i) = true ↔ pushes e (dest x i) := by
  have q : x.1.1.1.1.1.1 = n := v.size
  rw [d.trigger,blocked,scatter_at,q]
  constructor
  · rintro ⟨j,l,a⟩
    rw [badMark,q] at a
    split at a
    next _ => exact (v.bounded i u).ne a.symm |>.elim
    next b =>
      exact ⟨j,l,by simpa only [changeAt,dest,not_and_or] using b,a⟩
  rintro ⟨j,l,h,w⟩
  have t : ¬(x.1.1.1.1.2.1 j = pinAt x.1.1.1.1 (contact x) j ∧ factorAt (contact x) j = 0) :=
    fun r => h.elim (fun a => a r.1) (fun a => a r.2)
  exact ⟨j,l,by rw [badMark,ite_eq_right t];exact w⟩

end

/-! An exact transition on projected cells. A cold pop keeps the entire old backing, and a push writes precisely the old pivot, scalar and opaque handle. -/
section

theorem factor_eq (x : Cabinet F) (i : ℕ) :
    factorAt (unplug (contact x)) i = factorAt (contact x) i :=
  unplug_factor _ _ (short_age _ _)

theorem cold_cells (v : Physical x n) (u : i < n) (h : flags x i = false) :
    (thinPile ((hopBack x).2 i)).2.2 = (thinPile (x.2 i)).2.2 := by
  have a : wideAt (unplug (contact x)) i = false := h
  rw [next_pile x (u.trans_eq v.size.symm),install,a]
  simp only [Bool.false_eq_true,ite_false]
  split
  · rfl
  simp only [undo]
  split <;> rfl

open scoped Classical in
theorem hot_cells (d : Shows x n prev e) (v : Physical x n) (u : i < n)
    (h : flags x i = true) :
    let p := thinPile (x.2 i)
    thinPile ((hopBack x).2 i) =
      if pushes e (dest x i) then
        p.add e.1.1 (x.1.1.1.1.2.1 i) (factorAt (contact x) i) e.1.2 i
      else p.resize (longer p.1 e.1.1) := by
  have a : wideAt (unplug (contact x)) i = true := h
  have b : blocked (now x) (unplug (contact x)) = blocked x.1.1.1.1 (contact x) :=
    thin_blocked _ (factor_eq x)
  have p : pinAt (now x) (unplug (contact x)) i = dest x i := rfl
  dsimp only
  rw [next_pile x (u.trans_eq v.size.symm),install,ite_eq_left a,b,p,
    factor_eq,d.duration,d.packet]
  by_cases y : pushes e (dest x i)
  · rw [ite_eq_left y,ite_eq_left ((triggered d v u).mpr y)]
    rfl
  rw [ite_eq_right y,ite_eq_right (mt (triggered d v u).mp y)]
  rfl

end

/-! Each axis retains a single unfinished block, its initial header and a path for earlier changes. A mention closes the old block in constant time using the shared clocks. -/
abbrev Cursor (F : Type) := Bool × Block F × Path F × Pile F
abbrev Walk (F : Type) := Survey F × Mem (Cursor F)

def idle (F : Type) [Field F] : Cursor F :=
  (false,((0,0),(0,0),0,0),noPath F,blankPile F)

def close (d : Directory F) (s : Survey F) (i : ℕ) (c : Cursor F) :
    Path F × Pile F :=
  let b := c.2.1
  let q := segment s b
  let g := c.2.2.2
  (gather g i b q (origin d b) c.2.2.1,peek g i b q d.2.2 s.1.1)

def current (d : Directory F) (s : Survey F) (g₀ : Pile F)
    (info : ℕ × ℕ) (i : ℕ) (c : Cursor F) : Path F × Pile F :=
  if c.1 then close d s i c else (noPath F,info.1,info.2,g₀.2.2)

def startBlock (s : Survey F) (e : Event F) (k : ℕ) : Block F :=
  let u := e.2.2 k
  ((e.1.2.2.1 u.2.1,u.2.2.1),(s.1.1,(s.1.2 u.2.2.1).1),u.2.2.2.1,s.2.1.1+k)

def renew (d : Directory F) (s : Survey F) (G₀ : Mem (Pile F)) (e : Event F)
    (C : Mem (Cursor F)) (k : ℕ) : Cursor F :=
  let u := e.2.2 k
  let i := u.2.1
  (true,startBlock s e k,current d s (G₀ i) u.2.2.2.2 i (C i))

def send (d : Directory F) (s : Survey F) (G₀ : Mem (Pile F)) (e : Event F)
    (C : Mem (Cursor F)) (k : ℕ) (v : Mem (Cursor F)) :=
  if (e.2.2 k).1 then store v (e.2.2 k).2.1 (renew d s G₀ e C k) else v

def serve (d : Directory F) (s : Survey F) (G₀ : Mem (Pile F)) (e : Event F)
    (C : Mem (Cursor F)) := scan C (send d s G₀ e C) e.2.1

def step (d : Directory F) (G₀ : Mem (Pile F)) (e : Event F) (σ : ℕ) (w : Walk F) :
    Walk F := (recordEvent w.1 σ e,serve d w.1 G₀ e w.2)

def pass (A : Mem (Event F)) (d : Directory F) (G₀ : Mem (Pile F)) :=
  scan (beginSurvey F,fun _ => idle F) (fun σ w => step d G₀ (A σ) σ w)

def offices (A : Mem (Event F)) (d : Directory F) (G₀ : Mem (Pile F)) (σ : ℕ) :=
  (pass A d G₀ σ).2

theorem pass_survey (A : Mem (Event F)) (d : Directory F) (G₀ : Mem (Pile F)) (σ : ℕ) :
    (pass A d G₀ σ).1 = survey A σ := by
  induction σ with
  | zero => rfl
  | succ σ ih => exact congrArg (fun s => recordEvent s σ (A σ)) ih

theorem offices_step (A : Mem (Event F)) (d : Directory F) (G₀ : Mem (Pile F)) (σ : ℕ) :
    offices A d G₀ (σ+1) = serve d (survey A σ) G₀ (A σ) (offices A d G₀ σ) := by
  rw [← pass_survey A d G₀];rfl

end

end NR53.Front.Archive.Wide
