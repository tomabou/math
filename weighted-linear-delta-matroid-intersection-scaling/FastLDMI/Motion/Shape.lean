import FastLDMI.Motion.Decision

/-!
# Shape and grades of a simultaneous motion
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Motion
open Polar Port Star Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m : V → V} {B : Matrix V V K} {t : Finset V} {i j a : V}
  {q : V → ℤ} {c : ℤ} {s : State (H V) K}
  {d : Decision V K}

structure Shape (m : V → V) (t : Finset V) (d : Decision V K) : Prop where
  fix : ∀ i, d.group (d.group i) = d.group i
  star : ∀ i, d.group (m i) = d.group i
  same : ∀ ⦃i j⦄, d.group i = d.group j → d.mode i = d.mode j
  single : ∀ ⦃i j⦄, d.group i = d.group j → d.mode i ≠ .full → m i = m j
  special : ∀ ⦃i⦄, i ∈ t → d.mode i = .pin ∧ d.group i = i
  normal : ∀ ⦃i⦄, d.mode i = .full → d.row (d.group i) = 1
  blank : ∀ ⦃i⦄, d.mode i ≠ .full → d.row i = 0

structure Grading (q : V → ℤ) (c : ℤ) (d : Decision V K) : Prop where
  live : ∀ ⦃i⦄, d.mode i ≠ .off → q i % 2 = c % 2
  mono : ∀ ⦃i⦄, d.row i ≠ 0 → q (d.group i) = q i

def plan (m : V → V) (B : Matrix V V K) (t : Finset V) (s : State (H V) K) :=
  Motion.lower t s (s.label (problem m B t))

namespace Base
variable (u : Base m B t) (w : Stopped m B t) (x : s.Closed u.proper.model)
include x w

theorem reserved (e : (plan m B t s).group i = (plan m B t s).group j) (g : i ∈ t) :
    j = i := by
  have f := (u.group_iff w x).mp e
  rw [u.terminal_tag w x g] at f
  by_cases a : j ∈ t
  · rw [u.terminal_tag w x a] at f
    exact (inr.inj f).symm
  obtain ⟨_,_,r⟩ := u.real w x.valid a
  simp [r] at f

theorem shape : Shape m t (plan m B t s) := by
  constructor
  · intro i
    by_cases n : i ∈ t
    · simp [plan,Motion.lower,u.terminal_tag w x n,erase]
    obtain ⟨j,_,y⟩ := u.real w x.valid n
    have z := x.valid.shape.fix (inl i)
    rw [y] at z
    simp [plan,Motion.lower,y,erase,z]
  · intro i
    by_cases n : i ∈ t
    · rw [show m i = i from u.alone.fix i n]
    apply (u.group_iff w x).mpr
    have h := x.valid.shape.star (inl i)
    simpa [problem,head,n] using h
  · intro i j y
    by_cases n : i ∈ t
    · rw [u.reserved w x y n]
    have b : j ∉ t := fun a => n ((u.reserved w x y.symm a).symm ▸ a)
    simp only [plan,Motion.lower,if_neg b,if_neg n]
    exact (State.has_tag ((u.group_iff w x).mp y)).1
  · intro i j y n
    by_cases h : i ∈ t
    · rw [u.reserved w x y h]
    have k : j ∉ t := fun a => h ((u.reserved w x y.symm a).symm ▸ a)
    have z := (u.group_iff w x).mp y
    have g := (State.has_tag z).1
    have eq : (problem m B t).hub (inl i) = (problem m B t).hub (inl j) := by
      cases f : s.mode (inl i) with
      | off =>
        rw [← x.valid.shape.off f,← x.valid.shape.off (g.symm.trans f),z]
      | pin =>
        rw [← x.valid.shape.alone f,← x.valid.shape.alone (g.symm.trans f),z]
      | full => exact (n (by simp [plan,Motion.lower,h,f])).elim
    simpa [problem,head,h,k] using eq
  · intro i h
    simp [plan,Motion.lower,h,u.terminal_tag w x h,erase]
  · intro i f
    have h : i ∉ t := fun n => by simp [plan,Motion.lower,n] at f
    obtain ⟨j,_,y⟩ := u.real w x.valid h
    simp only [plan,Motion.lower,if_neg h] at f
    have k := x.valid.label_one f
    rw [y] at k
    simpa [plan,Motion.lower,y,erase] using k
  intro i n
  by_cases h : i ∈ t
  · exact u.terminal_row x h
  simp only [plan,Motion.lower,if_neg h] at n
  exact if_neg n

theorem grading (w' : Priced (problem m B t) (augmented q c) c)
    (p : s.Graded (augmented q c) c) : Grading q c (plan m B t s) := by
  constructor
  · intro i n
    apply p.live (inl i)
    by_cases a : i ∈ t
    · simp [State.active,State.mode,u.terminal_tag w x a,
        show s.kind (inr i) = .full from by
          simpa [State.mode,u.artificial_tag w x i] using u.artificial x i]
    simpa [plan,Motion.lower,a] using n
  intro i n
  have h : i ∉ t := fun y => n (u.terminal_row x y)
  have e := p.normal w' x.valid (i := inl i) n
  obtain ⟨j,_,y⟩ := u.real w x.valid h
  rw [y] at e
  simpa [plan,Motion.lower,y,erase,augmented] using e

end Base
end FastLDMI.Motion
