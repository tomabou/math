import NR53.LadderSchedule
import NR53.StackPop
import NR53.ProjectLook
import NR53.LadderBound

/-! The concrete disjoint opening provided by hopBack satisfies all local hypotheses of the prefix proof. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)

section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

theorem expire_price (k : w.guide.Heads) (a : w.opening k) (i : Fin n)
    (e : w.parts.ofAxis i = k) : w.guide.sign i = if k.val = i then 1 else -1 := by
  have b : w.guide.stage.pin i = k.val := congrArg Subtype.val e
  have y : w.guide.stage.level i = 1 := (Save.stage_at w.guide k i e).trans a.1
  change -w.guide.velocity i = if k.val = i then 1 else -1
  rw [w.guide.speed,b,y]
  by_cases h : k.val = i <;> simp [h]

set_option maxHeartbeats 900000 in
theorem returns : Return w.guide (w.peel.tight w.mid) w.peel.boss w.opening := by
  have u (k : w.guide.Heads) :
      ∀ x' ∈ Opening.pieces (w.peel.tight w.mid) w.peel.boss k,
        OnAxes {i | w.parts.ofAxis i = k} x' := by
    intro x' e
    exact Opening.support (R:=startHubs w.peel.hubs (climb x).1.1)
      (S:=startHubs w.parts (climb x).1.1) (l:=w.peel.tight w.mid)
      (f:=w.peel.boss) (b:=supportAt (evalAt n (climb x).1.1.1.2)
      (Wedge.home w.parts) w.peel.coeff) e w.reveals.parent (offset_axis (Wedge.home w.parts) _)
  refine ⟨w.reveals,w.peel.input w.mid,w.release,?_,w.expire_price,?_,u⟩
  · intro e d
    apply Wedge.Ladder.fixed_pair (R:=startHubs w.peel.hubs (climb x).1.1) (S:=startHubs w.parts (climb x).1.1) (w.peel.tight w.mid) (f:=w.peel.boss)
      (g:=w.peel.boss ((startHubs w.peel.hubs (climb x).1.1).tag e)) rfl
    · intro i a
      exact w.peel.axis w.mid i (by rw [(w.peel.belongs i).symm.trans a];exact d)
    · intro i j a _
      have l : ¬w.opening (w.parts.ofAxis i) := by rw [(w.peel.belongs i).symm.trans a];exact d
      change (matrixForm (tight_alt _ (matrixForm w.peel.K_alt))).val _ _ = 0
      rw [matrix_at,tightMatrix,of_apply,matrix_at,(w.peel.trivial i l).2.2,ite_self]
  · intro k h y m
    obtain ⟨_,e,d⟩ := Opening.even (R:=startHubs w.peel.hubs (climb x).1.1) (S:=startHubs w.parts (climb x).1.1) m (w.peel.exact_forms w.mid) paint_odd
    exact open_grade e paint_odd d (u k _ m) (w.parts.own _) (w.expire_price k h)

end

/-! One ranking and one nested sequence of permitted sets at an actual stop. The lower inclusion is unconditional with respect to how much of a tentative scan has run. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

theorem narrow : NarrowLift (w.peel.tight w.mid) w.opening := by
  intro i j t
  by_cases d : i = j
  · exact .inl d
  right
  have u : w.opening (w.parts.ofAxis j) := by
    by_contra e
    rw [w.peel.axis w.mid j e] at t
    exact t (by simp [Skew.axis,d])
  refine ⟨u,?_⟩
  change w.parts.ofAxis i = w.parts.ofAxis j
  change w.peel.L₀ (Skew.axis F j) i ≠ 0 at t
  unfold Peel.L₀ at t
  rw [offset_axis] at t
  have v : i = Wedge.home w.parts j := by
    by_contra h
    exact t (by simp [Skew.axis,d,h])
  rw [v,Wedge.home,w.parts.own]

def Timetable (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free) :=
  Schedule w.guide (w.peel.tight w.mid) w.peel.boss w.opening ρ Z

theorem timetables (a : Ranked w.guide ρ) : ∃ Z, w.Timetable ρ Z :=
  w.endTime.schedule w.returns a

theorem allowed (s : w.Timetable ρ Z) :
    Delayed.Allows w.peel.hubs (scope w.guide w.parts ρ N) (grants w.guide ρ Z N) :=
  grants_valid w.returns s

theorem exact_span {M : Table F w.peel.Tops (Fin n)} {A : Posted F (Fin n)}
    (s : w.Timetable ρ Z) (l : L ⊆ scope w.guide w.parts ρ N)
    (a : Delayed.Allows w.peel.hubs L (grants w.guide ρ Z N))
    (e : Delayed.Quiet (startHubs w.peel.hubs (hopBack x).1.1) M A L) :
    (Submodule.span F (A.v '' {i | A.used i})).map w.project =
      initialSpan F w.guide.active ρ N :=
  grant_exact w.endTime w.returns w.narrow s l a e

end

/-! A rank cut during a delayed scan. Its window records all possible values of individual projected coordinates on the actual confirmed directions. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

structure Window (ρ : Fin n → ℕ) (N : ℕ) (A : Posted F (Fin n)) : Prop where
  room : ∀ i, A.used i → Delayed.Inside (scope w.guide w.parts ρ N) (A.v i)
  span : (Submodule.span F (A.v '' {i | A.used i})).map w.project =
    initialSpan F w.guide.active ρ N

theorem window {M : Table F w.peel.Tops (Fin n)}
    (s : w.Timetable ρ Z) (l : L ⊆ scope w.guide w.parts ρ N)
    (a : Delayed.Allows w.peel.hubs L (grants w.guide ρ Z N))
    (e : Delayed.Quiet (startHubs w.peel.hubs (hopBack x).1.1) M A L) :
    w.Window ρ N A :=
  ⟨fun i u j b => e.inside i u j (fun t => b (l t)),w.exact_span s l a e⟩

theorem earlier_only (p : Delayed.Inside (scope w.guide w.parts ρ N) y)
    (l : w.project y i ≠ 0) : w.guide.active i ∧ ρ i < N :=
  (initial_iff (w.project y)).mp
    ((grant_bound (r:=ρ) (n:=N) w.returns w.narrow).inside p) _ l

namespace Window
variable {w} (win : w.Window ρ N A)
include win

theorem possible (a : A.used j) (u : w.project (A.v j) i ≠ 0) :
    w.guide.active i ∧ ρ i < N :=
  w.earlier_only (win.room j a) u

theorem represents (d : w.guide.active i) (r : ρ i < N) :
    ∃ j, A.used j ∧ w.project (A.v j) i ≠ 0 := by
  have e : Skew.axis F i ∈ (Submodule.span F (A.v '' {i | A.used i})).map w.project := by
    rw [win.span]
    exact Submodule.subset_span ⟨i,⟨d,r⟩,rfl⟩
  by_contra! u
  have k : Submodule.span F (A.v '' {i | A.used i}) ≤
      LinearMap.ker ((coord F i).comp w.project) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,a,rfl⟩
    exact u j a
  obtain ⟨z,h,t⟩ := e
  have l : w.project z i = 0 := k h
  simp [t,Skew.axis] at l

end Window

end

/-! P.21. At the first old nonzero position the contact is precisely the representative coefficient times the old entry. Earlier outputs of this same rank can have coefficient zero. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

def BeforePart (ρ : Fin n → ℕ) (N : ℕ) (j : Fin n) :=
  w.parts.ofAxis j ∉ groups w.parts w.guide.active ρ N

theorem before_apart (b : w.BeforePart ρ N j)
    (p : Delayed.Inside (scope w.guide w.parts ρ N) z) :
    Apart w.parts.ofAxis z (Skew.axis F j) := by
  intro i l e t
  by_cases d : l = j
  · subst l
    intro g
    have u : i ∈ scope w.guide w.parts ρ N := by by_contra v;exact e (p i v)
    exact b (g ▸ u.1)
  exact (t (by simp [Skew.axis,d])).elim

theorem first_dot (d : Function.Injective ρ)
    (l : ∀ j, w.guide.active j → ρ j < ρ i → y j = 0)
    (m : Delayed.Inside (scope w.guide w.parts ρ (ρ i+1)) z) :
    w.project z ⬝ᵥ y = w.project z i * y i := by
  unfold dotProduct
  rw [sum_eq_single i]
  · intro j _ e
    by_cases b : w.project z j = 0
    · simp [b]
    have a := w.earlier_only m b
    rw [l _ a.1 (lt_of_le_of_ne (Nat.le_of_lt_succ a.2) (fun c => e (d c))),mul_zero]
  · simp

theorem first_touch (d : Function.Injective ρ)
    (b : w.BeforePart ρ (ρ i+1) j) (u : w.guide.velocity j = 1)
    (l : ∀ k, w.guide.active k → ρ k < ρ i → w.previous k j = 0)
    (m : Delayed.Inside (scope w.guide w.parts ρ (ρ i+1)) z) :
    z ⬝ᵥ w.current *ᵥ w.minus (Skew.axis F j) =
      w.project z i * w.previous i j := by
  rw [w.cross (w.before_apart b m) (Guide.passive_ax u),w.first_dot d _ m]
  · exact congrArg (w.project z i * ·) (dot_axis ..)
  · intro k e t
    exact (dot_axis ..).trans (l k e t)

theorem survives (c : ¬w.opening (w.parts.ofAxis j)) :
    w.minus (Skew.axis F j) = Skew.axis F j := by
  rw [w.minus_eq,(w.peel.trivial j c).1,ite_self,zero_smul,sub_zero]

theorem source_first (c : ¬w.opening (w.parts.ofAxis j)) (u : w.guide.velocity j = 1) :
    eqRow w.peel.family (hopBack x).1.1 j = w.guide.pullRow (eqRow D x.1.1) j := by
  have t := w.cross_base (Guide.passive_ax u)
  rwa [w.survives c,dot_axis,dot_axis] at t

end

/-! First representatives and earliest external contact after opening, with simultaneous newly tight active contacts allowed elsewhere. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

def Leader (A : Posted F (Fin n)) (order : Fin n → ℕ) (i j : Fin n) :=
  A.used j ∧ w.project (A.v j) i ≠ 0 ∧
    ∀ k, A.used k → order k < order j → w.project (A.v k) i = 0

def Earliest (A : Posted F (Fin n)) (order : Fin n → ℕ) (y : Fin n → F) (j : Fin n) :=
  A.used j ∧ A.v j ⬝ᵥ w.current *ᵥ y ≠ 0 ∧
    ∀ k, A.used k → order k < order j → A.v k ⬝ᵥ w.current *ᵥ y = 0

namespace Window
variable {w} {order : Fin n → ℕ}

theorem leader (win : w.Window ρ (ρ i+1) A) (a : w.guide.active i)
    (order : Fin n → ℕ) : ∃ j, w.Leader A order i j := by
  let B := univ.filter fun j => A.used j ∧ w.project (A.v j) i ≠ 0
  have d : B.Nonempty := by
    obtain ⟨j,h,t⟩ := win.represents a (Nat.lt_succ_self _)
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,h,t⟩⟩
  obtain ⟨j,u,v⟩ := exists_min_image B order d
  obtain ⟨_,a,e⟩ := mem_filter.mp u
  refine ⟨j,a,e,fun k h l => ?_⟩
  by_contra t
  exact l.not_ge (v k (mem_filter.mpr ⟨mem_univ _,h,t⟩))

theorem parent (win : w.Window ρ (ρ i+1) A) (a : w.Leader A order i l)
    (d : Function.Injective ρ) (b : w.BeforePart ρ (ρ i+1) j)
    (u : w.guide.velocity j = 1)
    (e : ∀ k, w.guide.active k → ρ k < ρ i → w.previous k j = 0)
    (t : w.previous i j ≠ 0) :
    w.Earliest A order (w.minus (Skew.axis F j)) l := by
  refine ⟨a.1,?_,fun k h m => ?_⟩
  · rw [w.first_touch d b u e (win.room _ a.1)]
    exact mul_ne_zero a.2.1 t
  · rw [w.first_touch d b u e (win.room _ h),a.2.2 k h m,zero_mul]
end Window

end

/-! After a rank closes, a later extension retains its first representative. This covers an old parent shared by several surviving destinations. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

def Extends (A A' : Posted F (Fin n)) (order : Fin n → ℕ) :=
  ∀ i, A.used i → A'.used i ∧ A'.v i = A.v i ∧
    ∀ j, A'.used j → order j < order i → A.used j

variable {order : Fin n → ℕ}

theorem Leader.more (a : w.Leader A order i l) (d : Extends A A' order) :
    w.Leader A' order i l := by
  obtain ⟨v,c,u⟩ := d l a.1
  refine ⟨v,by rw [c];exact a.2.1,fun j t b => ?_⟩
  rw [(d j (u _ t b)).2.1]
  exact a.2.2 _ (u _ t b) b

theorem Earliest.more (a : w.Earliest A order y l) (d : Extends A A' order) :
    w.Earliest A' order y l := by
  obtain ⟨v,c,u⟩ := d l a.1
  refine ⟨v,by rw [c];exact a.2.1,fun j t b => ?_⟩
  rw [(d j (u _ t b)).2.1]
  exact a.2.2 _ (u _ t b) b

end

end Look

end NR53.Front
