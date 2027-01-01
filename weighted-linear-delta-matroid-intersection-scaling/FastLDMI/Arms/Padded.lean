import FastLDMI.Arms.Survey

/-! # Unused pairs padded with zero interactions -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar Scan

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t : Finset V} {X : I → Site V K} {D : Finset I}
    {f r u : V → K} {i : I} {j : V}

def pad (s : Finset V) (B : Matrix V V K) :=
  Matrix.of fun i j => if i ∈ s ∧ j ∈ s then B i j else 0

omit [Fintype V] in
theorem pad_in {i' : V} (m : i' ∈ s) (n : j ∈ s) : pad s B i' j = B i' j :=
  if_pos ⟨m,n⟩

omit [Fintype V] in
theorem pad_out (i : V) (n : j ∉ s) : pad s B i j = 0 :=
  if_neg (fun c => n c.2)

omit [Fintype V] in
theorem pad_alt (a : Alt B) (s : Finset V) : Alt (pad s B) := by
  constructor
  · intro i; simp [pad,a.diag]
  intro i j; simp [pad,a.skew i j,and_comm]
  split <;> simp

theorem pad_mul (m : Supp s u) (n : j ∈ s) :
    (pad s B *ᵥ u) j = (B *ᵥ u) j :=
  mv_congr m (fun _ p => pad_in n p)

theorem pad_zero (m : Supp (t \ s) u) : pad s B *ᵥ u = 0 := by
  ext i
  exact mv_vanish (A := pad s B) m (fun _ p => pad_out _ (mem_sdiff.mp p).2)

theorem Clean.padded (c : Clean h B s) : Clean h (pad s B) univ := by
  have e := pad_alt c.alt s
  refine ⟨c.binary,e,Whole.univ h,?_⟩
  intro t _ w k
  have g : t ⊆ s := by
    intro j n
    obtain ⟨i,_,a,_⟩ := k.edge_minor e n
    exact not_not.mp fun p => (e.flip a) (pad_out i p)
  exact c.none t g w (k.congr fun _ m _ n => (pad_in (g m) (g n)).symm)

theorem Clean.test_subset (c : Clean h B s) (w : Whole h t)
    (a : KernelTest (pad s B) t (piece s f) r) : t ⊆ s := by
  by_contra n
  have k := w.diff c.whole
  have m : (t \ s).Nonempty := sdiff_nonempty.mpr n
  have q := c.padded.broken (subset_univ _) k m
  obtain ⟨v,⟨⟨nv,_⟩,rv⟩,z⟩ := q.pole r
  apply z
  refine tested a _ ⟨nv.mono sdiff_subset,?_⟩ ?_ rv
  · intro i _
    exact congrFun (pad_zero (B := B) nv) i
  rw [dotProduct_comm,support_dot nv (v := piece s f) (w := 0) (fun i u =>
    if_neg (mem_sdiff.mp u).2),dotProduct_zero]

theorem Clean.pad_iff (c : Clean h B s) :
    hit h (pad s B) univ (piece s f) r ↔ hit h B s f r := by
  constructor
  · rintro ⟨t,_,w,m⟩
    have k := c.test_subset w m
    exact ⟨t,k,w,kernel_congr m (fun _ u _ v => pad_in (k u) (k v))
      (fun _ u => ⟨if_pos (k u),rfl⟩)⟩
  rintro ⟨t,k,w,m⟩
  exact ⟨t,subset_univ _,w,kernel_congr m (fun _ u _ v => (pad_in (k u) (k v)).symm)
    (fun _ u => ⟨(if_pos (k u)).symm,rfl⟩)⟩

theorem Clean.unit_away (c : Clean h B s) (n : j ∉ s) :
    ¬hit h B s f (Star.unitVec K j) := by
  rintro ⟨t,m,w,e⟩
  have g := c.broken m w (nonempty_of_test e)
  apply (g.signal _ _).mp e
  rw [Star.unit_dot]
  exact (g.flat _).1.1 j (fun h => n (m h))

end FastLDMI.Arms
