import FastLDMI.Arms.Acyclic
import FastLDMI.Scan

/-! # Restricting a two-probe witness to its only nonzero input block -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {A B : Matrix V V K} {f r g u : V → K} {s t : Finset V}

theorem local_test
    (inner : ∀ i ∈ s, ∀ j ∈ s, A i j = B i j)
    (base : ∀ i ∈ s, f i = g i ∧ r i = u i)
    (outer : ∀ i ∉ s, f i = 0 ∧ r i = 0 ∧ ∀ j ∈ s, A i j = 0)
    (test : KernelTest A t f r) : KernelTest B (t ∩ s) g u := by
  intro z a b m l k e
  have n : Supp s z := m.mono inter_subset_right
  have dot (x y : V → K) (w : ∀ i ∈ s, x i = y i) : x ⬝ᵥ z = y ⬝ᵥ z :=
    (dotProduct_comm _ _).trans ((support_dot n w).trans (dotProduct_comm _ _))
  refine test z a b (m.mono inter_subset_left)
    ((dot f _ fun i p => (base i p).1).trans l)
    ((dot r _ fun i p => (base i p).2).trans k) ?_
  intro i p
  by_cases q : i ∈ s
  · have d : (A *ᵥ z) i = (B *ᵥ z) i := dot _ _ (inner _ q)
    rw [d,e i (mem_inter.mpr ⟨p,q⟩)]
    simp [Pi.add_apply,(base i q).1,(base i q).2]
  obtain ⟨x,y,w⟩ := outer i q
  have j : (A *ᵥ z) i = 0 := mv_vanish (A := A) n w
  simp [j,x,y]

theorem local_hit (b : Binary h) (w : Whole h s)
    (inner : ∀ i ∈ s, ∀ j ∈ s, A i j = B i j)
    (base : ∀ i ∈ s, f i = g i ∧ r i = u i)
    (outer : ∀ i ∉ s, f i = 0 ∧ r i = 0 ∧ ∀ j ∈ s, A i j = 0)
    (test : Star.Pass h A f r) : hit h B s g u := by
  obtain ⟨t,_,k,m⟩ := (b.pass _ _ _).mp test
  exact ⟨_,inter_subset_right,k.meet w,local_test inner base outer m⟩

namespace ScanView
open Scan

variable (D : Data V K) (R : State V K) {i j : V}

def zone (i : V) := univ.filter (fun x => R.tag x = i)

def site (i : V) : Site V K :=
  ⟨zone R i,i,if R.mode i = .pin then Star.unitVec K i else R.label D⟩

def roots := univ.filter (fun i => R.tag i = i ∧ R.mode i ≠ .off)

variable {D R}

omit [Field K] in
@[simp] theorem mem_zone : j ∈ zone R i ↔ R.tag j = i := by simp [zone]

@[simp] theorem mem_site : j ∈ (site D R i).zone ↔ R.tag j = i := by simp [site]

omit [Field K] in
@[simp] theorem mem_roots : i ∈ roots R ↔ R.tag i = i ∧ R.active i := by simp [roots,State.active]

theorem pivot_site : (site D R i).pivot = i := rfl

omit [Field K] in
theorem mode_eq (e : R.tag j = i) (m : i ∈ roots R) : R.mode j = R.mode i :=
  (State.has_tag (e.trans (mem_roots.mp m).1.symm)).1

variable {M : Model D} (q : R.Closed M)
include q

theorem root_of_active (m : R.active i) : R.tag i ∈ roots R :=
  mem_roots.mpr ⟨q.valid.shape.fix i,fun e =>
    m (((State.has_tag (q.valid.shape.fix i)).1).symm.trans e)⟩

theorem in_whole (i : V) : Whole D.hub (site D R i).zone :=
  fun _ m _ e => mem_site.mpr ((q.valid.star_tag e).trans (mem_site.mp m))

theorem normal_one (m : i ∈ roots R) : (site D R i).normal i = 1 := by
  obtain ⟨z,w⟩ := mem_roots.mp m
  cases e : R.mode i with
  | off => exact (w e).elim
  | pin => simp [site,e]
  | full =>
    have a := q.valid.label_one e
    rw [z] at a
    simp [site,e,a]

theorem pin_case (b : Binary D.hub) (p : R.mode i = .pin) (m : i ∈ roots R)
    (n : j ∈ (site D R i).zone) : j = i ∨ j = D.hub i := by
  have g := mem_site.mp n
  have t := q.valid.shape.alone (mode_eq g m |>.trans p)
  rw [g] at t
  by_cases f : D.hub j = j
  · exact Or.inr (f.symm.trans t.symm)
  have k := (q.valid.shape.pin p).1
  rw [(mem_roots.mp m).1] at k
  exact Or.inl (b.arm_eq (Ne.symm k) f t.symm)

end ScanView
end FastLDMI.Arms
