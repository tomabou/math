import FastLDMI.DTree.Trial

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Removing the dormant children

Outside the processing set, the arm is the dummy for the empty
choice. Its only incident entry is a unit in the corresponding
hub column. Consequently the inactive hub coordinate vanishes in
each needed inverse column.
-/

abbrev window (T : Type) [Fintype T] (d : Finset I) := axes (univ : Finset T) d

def Quiet (a : Heads g) (v : Signals g K) (d : Finset I) :=
  ∀ j ∉ d, v j = Star.unitVec K (a j)

def clip (d : Finset I) (x : Axes T I → K) : Axes T I → K :=
  fun i => if i ∈ window T d then x i else 0

variable {v : Signals g K} {d : Finset I} {j : I} {y : Axes T I → K}

omit [DecidableEq I] [DecidableEq T] [Fintype I] in
@[simp] theorem arm_mem (d : Finset I) (j : I) : arm T j ∈ window T d ↔ j ∈ d :=
  inr_mem_disjSum.trans inr_mem_disjSum

omit [DecidableEq I] [DecidableEq T] [Fintype I] in
@[simp] theorem hub_mem (d : Finset I) (j : I) : hub T j ∈ window T d ↔ j ∈ d :=
  inr_mem_disjSum.trans inl_mem_disjSum

omit [DecidableEq I] [DecidableEq T] [Fintype I] in
theorem outside {i : Axes T I} (h : i ∉ window T d) :
    ∃ j ∉ d, i = hub T j ∨ i = arm T j := by
  rcases i with i|(i|i)
  · simp [window] at h
  · exact ⟨i,mt (hub_mem d i (T:=T)).mpr h,Or.inl rfl⟩
  exact ⟨i,mt (arm_mem d i (T:=T)).mpr h,Or.inr rfl⟩

omit [Fintype I] in
theorem clip_supp (d : Finset I) (y : Axes T I → K) : Supp (window T d) (clip d y) :=
  fun _ m => if_neg m

omit [Fintype I] [Fintype T] in
theorem dormant_row (u : Quiet a v d) (n : j ∉ d) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) (x : Axes T I) :
    table a v E F B (arm T j) x = if x = hub T j then 1 else 0 := by
  rw [Channel.table_pair]
  rcases x with x|(x|x)
  · simp [arm,hub,Channel.liftSignal,Channel.pair,Channel.bump,Channel.pinAt,
      u j n,Channel.dir_atom_eq]
  · simp [arm,hub,Channel.liftSignal,Channel.pair,Channel.bump,Channel.pinAt,
      u j n,Channel.dir_atom_eq,Star.unitVec]
  simp [arm,hub,Channel.liftSignal,Channel.pair,Channel.bump,Channel.pinAt,
    u j n,Channel.dir_atom_eq]

theorem dormant_mv (u : Quiet a v d) (n : j ∉ d) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) (y : Axes T I → K) :
    (table a v E F B *ᵥ y) (arm T j) = y (hub T j) := by
  change table a v E F B (arm T j) ⬝ᵥ y = _
  rw [show table a v E F B (arm T j) = Star.unitVec K (hub T j) from by
    ext i; simp [dormant_row u n,Star.unitVec,Pi.single_apply], Star.unit_dot]

theorem clip_mv (u : Quiet a v d) (t : Alt E) (q : Alt B) (F : Matrix T V K)
    (z : ∀ j ∉ d, y (hub T j) = 0)
    (i : Axes T I) (n : ∀ j ∉ d, i ≠ hub T j) :
    (table a v E F B *ᵥ clip d y) i = (table a v E F B *ᵥ y) i := by
  refine sum_congr rfl fun k _ => ?_
  by_cases m : k ∈ window T d
  · rw [clip,if_pos m]
  rw [clip,if_neg m,mul_zero]
  obtain ⟨j,b,rfl|rfl⟩ := outside m
  · rw [z j b,mul_zero]
  dsimp only
  rw [(table_alt a v t q F).skew,dormant_row u b,if_neg (n j b),neg_zero,zero_mul]

theorem null_on (u : Quiet a v d) (t : Alt E) (q : Alt B) (F : Matrix T V K)
    (z : ∀ j ∉ d, y (hub T j) = 0) {i : Axes T I} (m : i ∈ window T d) :
    (table a v E F B *ᵥ clip d y) i = (table a v E F B *ᵥ y) i :=
  clip_mv u t q F z i fun j n w => n ((hub_mem d j).mp (w ▸ m))

omit [Fintype V] in
theorem response_clip {h : V} {x : Axes Bool I → K}
    (u : Quiet a v d) (z : ∀ j ∉ d, x (hub Bool j) = 0) :
    output a v h (clip d x) = output a v h x := by
  have e : pin a v *ᵥ (clip d x ∘ inr) = pin a v *ᵥ (x ∘ inr) := by
    apply eqV g
    intro j
    rw [pin_at,pin_at]
    by_cases n : j ∈ d
    · simp [clip,n,window]
    have b : away (a j) (v j) = 0 := by
      rw [u j n]
      ext i; by_cases m : i = a j <;> simp [away,m]
    rw [expand,expand,b]
    change clip d x (hub Bool j) • _ + _ = x (hub Bool j) • _ + _
    rw [clip,if_neg (mt (hub_mem d j).mp n),z j n,smul_zero,smul_zero]
  rw [output,output,e,clip,if_pos (by simp [window])]


end
end FastLDMI.DTree
