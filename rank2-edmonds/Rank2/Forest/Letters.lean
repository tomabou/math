import Rank2.Forest.Draft

/-!
# Inherited certificates on contracted trees

A seal is retained for every component containing a sealed subtree.
The paid search returns an old vertex number for each class of record.
Copy the record of the unique old component of that vertex, with the
new membership proofs attached. No universal search for a seal occurs.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Draft
open Internal Circuit
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] {Y : Memory m p}
    {J : Journal Y} {C : Mid m K} {R : EntryTable m p K} {x : Probe p K}
    {P : Draft J} {r : P.Nodes} {D B A T : Support m}

abbrev Letter (P : Draft J) (r : P.Nodes) := Stamp P.D (P.shape r) (Fin p)

structure Truth (P : Draft J) (r : P.Nodes) (s : P.Letter r) : Prop where
  valid : ∀ {K : Type} [Field K] {C : Mid m K} {R : EntryTable m p K} {x : Probe p K},
    P.Accurate C R x → Stamp.Valid C R s ∧ s.OneWay C (R*x)
  occupied : s ≠ .free

def unlock (s : Stamp D B (Fin p)) (h : s.locked = true) : Seal B (Fin p) :=
  match s with
  | .inner t => t
  | .free => by contradiction
  | .outer .. => by contradiction

theorem unlock_eq (s : Stamp D B (Fin p)) (h : s.locked = true) : s = .inner (unlock s h) := by
  cases s <;> first | rfl | contradiction

def saved (P : Draft J) (r : P.Nodes) (h : (P.snapshot.index r).locked.1 = true) :
    Seal (P.shape r) (Fin p) :=
  let i := Y.cover.owner _ (P.snapshot.locks r h)
  let hs := P.snapshot.locked r h
  (unlock (P.S i) hs.1).enlarge (Plan.inherit i _ hs.2)

theorem saved_truth (P : Draft J) (r : P.Nodes) (h : (P.snapshot.index r).locked.1 = true) :
    P.Truth r (.inner (P.saved r h)) := by
  refine ⟨?_,by simp⟩
  intro K _ C R x hp
  let i := Y.cover.owner _ (P.snapshot.locks r h)
  have hh := hp.kept i
  rw [unlock_eq _ (P.snapshot.locked r h).1] at hh
  refine ⟨?_,trivial⟩
  rw [saved,Stamp.Valid,Seal.enlarge_guards]
  exact hh

def Beyond (T : Support m) (s : Stamp D B (Fin p)) :=
  ∃ u v, s.edge = some (u,v) ∧ T u = true ∧ T v = false

theorem beyond_outer {i j : Fin m} {c d : Fin p} {b : Bool}
    {hi : B i = true} {hj : D j = true} {hn : B j = false}
    (h : Beyond T (.outer i j c d b hi hj hn)) :
    T i = true ∧ T j = false := by simpa [Beyond,Stamp.edge] using h

def lift (s : Stamp D B (Fin p)) (he : Inside D A) (ho : Beyond T s) : Stamp A T (Fin p) :=
  match s with
  | .outer i j c d b _ hj _ =>
      .outer i j c d b (beyond_outer ho).1 (he _ hj) (beyond_outer ho).2
  | .free => by simp [Beyond,Stamp.edge] at ho
  | .inner _ => by simp [Beyond,Stamp.edge] at ho

theorem lift_ne (s : Stamp D B (Fin p)) (he : Inside D A) (ho : Beyond T s) :
    lift s he ho ≠ .free := by
  cases s with
  | outer => simp [lift]
  | _ => simp [Beyond,Stamp.edge] at ho

theorem lift_valid (s : Stamp D B (Fin p)) (he : Inside D A) (ho : Beyond T s)
    (hs : Stamp.Valid C R s)
    (hor : ∀ i j, s.edge = some (i,j) → T i = true → T j = false →
      orient C (R*x) i j = 0 ∨ orient C (R*x) j i = 0) :
    Stamp.Valid C R (lift s he ho) ∧ (lift s he ho).OneWay C (R*x) := by
  cases s with
  | outer i j c d b hi hj hn =>
    exact ⟨hs,hor i j rfl (beyond_outer ho).1 (beyond_outer ho).2⟩
  | _ => simp [Beyond,Stamp.edge] at ho

def pending (P : Draft J) (r : P.Nodes) (h : (P.snapshot.index r).outer.1 = true) :
    P.Letter r :=
  let i := Y.cover.owner _ (P.snapshot.exterior r h)
  lift (P.S i) P.extendsOld (P.snapshot.outer r h)

theorem pending_truth (P : Draft J) (r : P.Nodes) (h : (P.snapshot.index r).outer.1 = true) :
    P.Truth r (P.pending r h) := by
  refine ⟨?_,lift_ne _ _ _⟩
  intro K _ C R x hp
  exact lift_valid _ _ _ (hp.kept _) (fun _ _ e => hp.one_way r e)

theorem if_locked (h : P.plan.fromLocked r) :
    ∃ e, P.Truth r (.inner e) :=
  ⟨_,P.saved_truth r ((P.snapshot.locked_iff r).mpr h)⟩

theorem if_outside (h : P.plan.fromOutside r) :
    ∃ s, P.Truth r s :=
  ⟨_,P.pending_truth r ((P.snapshot.outer_iff r).mpr h)⟩

abbrev Report (P : Draft J) := ∀ r : P.Nodes, Option (Seal (P.shape r) (Fin p))

def ok (z : P.Report) (r : P.Nodes) := (z r).isNone

def deliver (z : P.Report) (r : P.Nodes) : P.Letter r :=
  if h : (P.snapshot.index r).locked.1 then .inner (P.saved r h)
  else if g : (P.snapshot.index r).outer.1 then P.pending r g
  else (z r).elim .free Stamp.inner

variable {z : P.Report}

theorem sealed (z : P.Report) (h : P.plan.fromLocked r) :
    ∃ s, deliver z r = .inner s := by
  rw [deliver,dite_eq_left ((P.snapshot.locked_iff r).mpr h)]
  exact ⟨_,rfl⟩

theorem free (z : P.Report) (r : P.Nodes) :
    P.plan.select (ok z) r = true ↔ deliver z r = .free := by
  have hi : (P.snapshot.index r).locked.1 = true ↔ P.plan.fromLocked r :=
    P.snapshot.locked_iff r
  have ho : (P.snapshot.index r).outer.1 = true ↔ P.plan.fromOutside r :=
    P.snapshot.outer_iff r
  unfold deliver
  by_cases h : P.plan.fromLocked r
  · rw [dite_eq_left (hi.mpr h)]
    simp [Plan.select,Plan.available,h]
  rw [dite_eq_right (mt hi.mp h)]
  by_cases g : P.plan.fromOutside r
  · rw [dite_eq_left (ho.mpr g)]
    have hh := (P.pending_truth r (ho.mpr g)).occupied
    simp [Plan.select,Plan.available,g,hh]
  rw [dite_eq_right (mt ho.mp g)]
  cases he : z r <;> simp [Plan.select,Plan.available,g,h,ok,he]

structure Screened (P : Draft J) (C : Mid m K) (R : EntryTable m p K) (x : Probe p K)
    (z : P.Report) : Prop where
  exact : ∀ r, P.available r → (ok z r = true ↔ Screen (P.shape r) C (R*x) R)
  kept : ∀ r, P.available r → ∀ s, z r = some s →
    Stamp.Valid (D := P.D) C R (.inner s)

theorem Screened.delivered (hz : P.Screened C R x z) (hp : P.Accurate C R x) (r : P.Nodes) :
    Stamp.Valid C R (deliver z r) ∧ (deliver z r).OneWay C (R*x) := by
  unfold deliver
  split
  · next h => exact (P.saved_truth r h).valid hp
  · next h =>
    split
    · next g => exact (P.pending_truth r g).valid hp
    · next g =>
      cases he : z r with
      | none => exact ⟨trivial,trivial⟩
      | some e => exact ⟨hz.kept _ ⟨mt (P.snapshot.locked_iff r).mpr h,
          mt (P.snapshot.outer_iff r).mpr g⟩ e he,trivial⟩

end Rank2.Forest.Draft
