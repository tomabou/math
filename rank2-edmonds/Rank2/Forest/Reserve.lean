import Rank2.Forest.OriginScan
import Rank2.Forest.SecondScan
import Rank2.Forest.ThirdScan

/-! Combining retained records with the current normalized row space. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Space

variable {m p d w h t : ℕ} {K I J : Type} [Field K] [Fintype I] [DecidableEq I]
    {Y O : Memory m p} {C C₀ : Mid m K} {R R₀ : EntryTable m p K}
    {v u : Probe p K} {e : I → Line m}
    {A : Wire} {g : Gauge K} {x : A K} {s : Sight A Y}
    {H : Tracks O Y} {a : Archive O} {F : Matrix J (Line m) K}
    {U : Matrix I (Line m) K}

structure Reserve (H : Tracks O Y) (a : Archive O) (C₀ : Mid m K)
    (R₀ : EntryTable m p K) (C : Mid m K) (R : EntryTable m p K)
    (v u : Probe p K) (F : Matrix J (Line m) K) (U : Matrix I (Line m) K)
    (e : I → Line m) : Prop where
  origin : O.Original C₀ R₀ u
  archive : a.Full C₀ R₀ u
  valid : a.Valid C R u
  aligned : H.Aligned (R₀*u) (R*v)
  space : MainSpace H (C₀*O.forest.Q C₀ (R₀*u)) C (R*v) F U
  reduced : Reduced e U

namespace Reserve

theorem primary (hr : Reserve H a C₀ R₀ C R v u F U e) :
    (F*Y.forest.Q C (R*v)).submatrix id e = 0 → F*Y.forest.Q C (R*v) = 0 :=
  (hr.reduced.zero hr.space.first).mp

def Secondary (Y : Memory m p) (C : Mid m K) (R : EntryTable m p K)
    (v u : Probe p K) (i : Fin m) : Option (Entrance m p) → Prop
  | none => Y.forest.active i = false → ∀ j q, (C*Y.forest.Q C (R*v)) (i,j) q = 0
  | some y => y.Valid Y.forest.active (Board.place C R v u) i

theorem sound (hr : Reserve H a C₀ R₀ C R v u F U e)
    {i : Fin m} (hi : Y.forest.active i = false) (he : a.second i = none)
    (hh : ∀ j k, (C*Y.forest.Q C (R*v)) (i,j) (e k) = 0) :
    ∀ j q, (C*Y.forest.Q C (R*v)) (i,j) q = 0 := by
  intro j q
  have hs := hr.archive.second hr.space hi he j
  have hz := (hr.reduced.zero hs).mp (Matrix.ext fun _ k => hh j k)
  exact congrArg (fun M => M () q) hz

variable [DecidableEq K] {z : Bank A (Line m) I}

def find (s : Sight A Y) (a : Archive O) (e : I → Line m)
    (z : Bank A (Line m) I) (i : Fin m) : Select A (Option (Entrance m p)) :=
  if Y.forest.active i then .label none else
  match a.second i with
  | some r => .label (some (Archive.entry r))
  | none =>
    (Archive.visit s e z i).bind fun r =>
      .label (r.map (fun j => ⟨j.1,j.2.2.badge false⟩))

theorem found (hr : Reserve H a C₀ R₀ C R v u F U e)
    (hs : s.Ready g x C R v u w h)
    (hz : Delivers g z x ((C*Y.forest.Q C (R*v)).submatrix id e) d t)
    (i : Fin m) :
    Selects g (find s a e z i) x (Secondary Y C R v u i)
      (Archive.secondPrice m w d (Fintype.card I)) (max t (Sight.peak h)) := by
  unfold find
  split
  · next hi => exact Selects.label (fun hh => Bool.noConfusion (hi.symm.trans hh))
  next hi =>
  have h₀ := Bool.eq_false_iff.mpr hi
  cases he : a.second i with
  | some y => exact Selects.label (hr.valid.entrance H he h₀)
  | none =>
    refine (Archive.visited hs hz i).map ?_
    rintro (_|j) hj
    · exact fun _ => hr.sound h₀ he hj
    · exact ⟨h₀,Memo.badge_ok (t := false) hj⟩

def starts (s : Sight A Y) (a : Archive O) (e : I → Line m)
    (z : Bank A (Line m) I) : Select A (Fin m → Option (Entrance m p)) :=
  Flow.assured (find s a e z)

theorem started (hr : Reserve H a C₀ R₀ C R v u F U e)
    (hs : s.Ready g x C R v u w h)
    (hz : Delivers g z x ((C*Y.forest.Q C (R*v)).submatrix id e) d t) :
    Selects g (starts s a e z) x (fun y => ∀ i, Secondary Y C R v u i (y i))
      (m*Archive.secondPrice m w d (Fintype.card I)) (max t (Sight.peak h)) := by
  have hp := Selects.assured (F := find s a e z) (U := Secondary Y C R v u)
    (v := fun _ => Archive.secondPrice m w d (Fintype.card I)) (hr.found hs hz)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hp
  exact hp

end Reserve
end Rank2.Forest
