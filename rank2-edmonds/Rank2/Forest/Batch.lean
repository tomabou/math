import Rank2.Forest.Areas

/-!
# Lists of proposals, with their full support and condition lengths
These quantities depend only on static outputs of earlier tests.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit

structure Job (A : Wire) (m : ℕ) (J T : Type) where
  sites : Support m
  rules : List (Test (Key m J T))
  atPoint : Code A (Point m)

namespace Job
variable {A D : Wire} {m d n : ℕ} {J T K : Type} [Field K] [DecidableEq K]
    {L : Capacity} {g : Gauge K} {a : A K} {P : Palette m J T K} {x : Fin m → K}
    {l r : List (Job A m J T)} {j : Job A m J T}

def Good (g : Gauge K) (L : Capacity) (a : A K) (P : Palette m J T K) (x : Fin m → K)
    (j : Job A m J T) :=
  Runs g j.atPoint a (Offer g L.point P x j.sites j.rules) (10*L.rate) L.peak

def footprint (l : List (Job A m J T)) := areas sites l

def tests (l : List (Job A m J T)) := l.flatMap rules

def volume (l : List (Job A m J T)) :=
  (l.map fun j => 1+count j.sites+weight j.rules).sum

@[simp] theorem footprint_nil : footprint ([] : List (Job A m J T)) = blank m := rfl

@[simp] theorem footprint_cons : footprint (j::l) = joint j.sites (footprint l) := rfl

@[simp] theorem footprint_append : footprint (l++r) = joint (footprint l) (footprint r) :=
  areas_append .. 

theorem narrow (h : l ⊆ r) : Inside (footprint l) (footprint r) := areas_mono h

@[simp] theorem tests_nil : tests ([] : List (Job A m J T)) = [] := rfl

@[simp] theorem tests_cons : tests (j::l) = j.rules ++ tests l := rfl

@[simp] theorem tests_append : tests (l++r) = tests l ++ tests r := by
  simp [tests]

@[simp] theorem volume_nil : volume ([] : List (Job A m J T)) = 0 := rfl

@[simp] theorem volume_cons : volume (j::l) = 1+count j.sites+weight j.rules + volume l := rfl

@[simp] theorem volume_append : volume (l++r) = volume l + volume r := by simp [volume]

theorem volume_bound (l : List (Job A m J T)) :
    l.length+count (footprint l)+weight (tests l) ≤ volume l := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.length_cons,footprint_cons,tests_cons,weight_append,volume_cons]
    have := joint_count j.sites (footprint l)
    omega

def half (l : List (Job A m J T)) := l.length / 2
def first (l : List (Job A m J T)) := l.take (half l)
def last (l : List (Job A m J T)) := l.drop (half l)

theorem first_sub (l : List (Job A m J T)) : first l ⊆ l := List.take_subset ..

theorem last_sub (l : List (Job A m J T)) : last l ⊆ l := List.drop_subset ..

theorem halves (l : List (Job A m J T)) : first l ++ last l = l := List.take_append_drop ..

theorem halves_le (hn : l.length ≤ 2^(n+1)) :
    (first l).length ≤ 2^n ∧ (last l).length ≤ 2^n := by
  simp only [first,last,half,List.length_take,List.length_drop]
  rw [pow_succ] at hn
  omega

theorem volumes (l : List (Job A m J T)) : volume (first l) + volume (last l) = volume l := by
  rw [←volume_append,halves]

theorem tests_split (l : List (Job A m J T)) : tests (first l) ++ tests (last l) = tests l := by
  rw [←tests_append,halves]

end Job
end Rank2.Forest.Circuit
