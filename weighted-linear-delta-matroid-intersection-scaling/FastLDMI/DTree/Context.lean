import FastLDMI.DTree.Sheet

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Mapping the working slots to mathematical channels -/

namespace Slots

variable {R : Type} [DecidableEq R] [Fintype R]
    {d w : Finset I} {j : I} {i : Axes T I} {x : Slots T I R}
    {v : Signals g K}

abbrev Chart (g : V → I) (T K R : Type) := Slots T I R → Channel g T K

def read (a : Heads g) (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K)
    (c : Chart g T K R) : Mat (Slots T I R) K :=
  fun x y => Channel.pair a E F B (c x) (c y)

def Models (c : Chart g T K R) (w : Finset I) (v : Signals g K) :=
  ∀ i, c (index R w i) = Channel.liftSignal v i

def Offered (c : Chart g T K R) (j : I) (r : Part g j → R) :=
  ∀ i, c (raw T I (r i)) = .arm j (Star.unitVec K i)

def set (c : Chart g T K R) (j : I) (z : Part g j → K) :=
  Function.update c (fresh T R j) (.arm j z)

variable {c : Chart g T K R}

omit [Fintype T] [DecidableEq T] [Fintype R] [DecidableEq R] [Fintype I] in
theorem read_alt (a : Heads g) (t : Alt E) (b : Alt B) (F : Matrix T V K)
    (c : Chart g T K R) : Alt (read a E F B c) :=
  ⟨fun _ => (Channel.alt _ t b F).diag _,fun _ _ => (Channel.alt _ t b F).skew _ _⟩

omit [Fintype T] [Fintype I] [Fintype V] [Fintype R] [DecidableEq V] [Field K] in
theorem Models.set (p : Models c w v) (z : Part g j → K) :
    Models (set c j z) (insert j w) (Function.update v j z) := by
  rintro (x|(x|x))
  · simpa [Slots.set,index,fresh,Channel.liftSignal] using p (inl x)
  · simpa [Slots.set,index,fresh,Channel.liftSignal] using p (inr (inl x))
  by_cases u : x = j
  · subst x
    rw [index,if_pos (mem_insert_self j w),Slots.set,Function.update_self,Channel.liftSignal,Function.update_self]
  by_cases y : x ∈ w <;> simpa [arm,y,Slots.set,index,fresh,old,Channel.liftSignal,u,Function.update_of_ne] using p (arm T x)

omit [Fintype T] [Fintype I] [Fintype V] [Fintype R] in
theorem Offered.set {l : I} {r : Part g l → R}
    (p : Offered c l r) (z : Part g j → K) :
    Offered (set c j z) l r := by
  intro i
  rw [Slots.set,Function.update_of_ne (by simp [raw,fresh]),p]

omit [Fintype I] [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] in
theorem Models.at (p : Models c w v) (a : Heads g) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) (i k : Axes T I) :
    table a v E F B i k = read a E F B c (index R w i) (index R w k) := by
  rw [Channel.table_pair,read,p,p]

theorem Models.regular (p : Models c w v) (y : Quiet a v d)
    (t : Alt E) (b : Alt B) :
    Reg (read a E F B c) (mask T R d w) ↔ IsUnit (table a v E F B).det := by
  have u : Reg (table a v E F B) (window T d) ↔ Reg (read a E F B c) (mask T R d w) :=
    (reg_image (s:=window T d) (j:=index R w) (injective R w) (fun i _ k _ => p.at a E F B i k)).symm
  exact u.symm.trans ⟨clip_unit y t b,clip_regular y t b⟩

theorem Models.col {Z : Mat (Slots T I R) K}
    (p : Models c w v) (y : Quiet a v d) (t : Alt E) (b : Alt B)
    (u : IsUnit (table a v E F B).det)
    (s : Pivot (read a E F B c) (mask T R d w) Z) (q : Alt Z)
    {k : Axes T I} (h : k ∈ window T d) :
    clip d (fun i => Z (index R w i) (index R w k)) =
      clip d (((table a v E F B)⁻¹).col k) :=
  table_column (injective R w) t b y u s (read_alt _ t b F c) q
    (fun i _ k _ => p.at _ _ _ _ i k) h

end Slots

end
end FastLDMI.DTree
