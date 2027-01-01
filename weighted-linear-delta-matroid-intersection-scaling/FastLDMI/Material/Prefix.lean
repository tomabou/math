import FastLDMI.Material.Instruction

/-!
# Prefix layout and disjoint scratch allocation

Physical coordinates occupy the initial segment. The union of all
temporary allocations of the current stream fits in the remaining
segment. Only the as-yet unallocated columns have to stay blank.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {a : ℕ} {h : m ≤ n} {v : Instruction K m} {xs ys : Program K m}

def firstAxes (h : m ≤ n) : Layout m n where
  pos := Fin.castLE h
  atIndex i := if e : i.val < m then some ⟨i.val,e⟩ else none

def reserve (a : ℕ) (e : a+k ≤ n) (i : Fin k) : Fin n := ⟨a+i.val,(Nat.add_lt_add_left i.isLt a).trans_le e⟩

def Free (A : Sq K n) (a : ℕ) := ∀ j : Fin n, a ≤ j.val → Blank A j

theorem prefix_valid (h : m ≤ n) : (firstAxes h).Valid := by
  intro i j
  simp only [firstAxes]
  split
  · simp [Fin.ext_iff,eq_comm]
  · rename_i t; simp [Fin.ext_iff]; omega

theorem prefix_free (h : m ≤ n) {j : Fin n} (a : m ≤ j.val) :
    (firstAxes h).atIndex j = none := by simp [firstAxes,not_lt.mpr a]

theorem allocation (h : m ≤ n) (t : m ≤ a) (e : a+k ≤ n) : Slot (firstAxes h) (reserve a e) := by
  refine ⟨prefix_valid _,fun i j eq => ?_,fun i => ?_⟩
  · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  · exact prefix_free _ (t.trans (Nat.le_add_right ..))

def embedZone (_h : m ≤ n) (z : Flags m) (i : Fin n) :=
  if e : i.val < m then z ⟨i.val,e⟩ else false

def ordinary (h : m ≤ n) (i : Fin m) (r : Fin m → K) (z : Flags m) : Gate K n :=
  ⟨(firstAxes h).pos i,(firstAxes h).extend r,embedZone h z,false⟩

theorem ordinary_valid (h : m ≤ n) {i : Fin m} {r : Fin m → K} {z : Flags m}
    (v : (Gate.mk i r z false).Valid) : (ordinary h i r z).Valid := by
  constructor
  · intro x y u a b l t
    change embedZone h z x = true at l
    change embedZone h z u = true at t
    change embedZone h z y = true
    by_cases e : u.val < m
    · have d : y.val < m := lt_of_le_of_lt b e
      have c : x.val < m := lt_of_le_of_lt a d
      rw [embedZone,dif_pos c] at l
      rw [embedZone,dif_pos e] at t
      rw [embedZone,dif_pos d]
      exact v.1 _ _ _ a b l t
    · simp [embedZone,e] at t
  · intro _ x y
    by_cases e : x.val < m
    · have f : r ⟨x.val,e⟩ ≠ 0 := by simpa [ordinary,Layout.extend,firstAxes,e] using y
      change embedZone h z x = true
      rw [embedZone,dif_pos e]
      exact v.2 rfl _ f
    · simp [ordinary,Layout.extend,firstAxes,e] at y

def insertInk (h : m ≤ n) (w : Ink K m) : Ink K n :=
  ⟨(firstAxes h).pos w.i,(firstAxes h).pos w.j,w.c⟩

def expand (h : m ≤ n) (a : ℕ) : Instruction K m → List (Event K n)
  | .add w => [.write (insertInk h w)]
  | .ordinary i r z => [.fan (ordinary h i r z)]
  | .many k g R =>
    if e : a+k ≤ n then pair (firstAxes h) (reserve a e) g R else []

def compile (h : m ≤ n) (a : ℕ) : Program K m → List (Event K n)
  | [] => []
  | v::xs => expand h a v ++ compile h (a+v.width) xs

end
end FastLDMI.Material
