import FastLDMI.Numeric.Metric

/-!
# Removing an empty degree-two position

The two incident rows separate exactly the same pairs of live terminals.
Concentrate their combined length on one row, then contract the other.
Every remaining degree and terminal multiplicity is unchanged.
-/

namespace FastLDMI.Numeric.Tree

open Finset

variable {T V : Type} [DecidableEq V] (B : Tree T V)

def concentrate (e f : V) : Tree T V :=
  {B with len := fun g => if g = e then 0 else if g = f then B.len e + B.len f else B.len g}

def suppress (v e f : V) :=
  (B.concentrate e f).contract e v (B.opposite v e)

structure Junction (U : Finset T) (v e f : V) : Prop where
  shape : B.Shape
  pos : B.Positive
  separate : e ≠ f
  incidence : B.incident v = {e,f}
  empty : B.number U v = 0

variable {B} {U : Finset T} {v e f : V}

private theorem opposites : ∀ (a b c d e f : Bool),
    (a ≠ b ↔ ¬(d ≠ e)) → (a ≠ c ↔ ¬(d ≠ f)) → (b ≠ c ↔ e ≠ f) := by decide

namespace Junction

variable (j : B.Junction U v e f)
include j

theorem first : e ∈ B.incident v := by simp [j.incidence]
theorem second : f ∈ B.incident v := by simp [j.incidence]
theorem link : B.Link e v (B.opposite v e) := j.shape.link j.first

theorem degree_two : B.degree v = 2 := by simp [degree,j.incidence,j.separate]

theorem vanishes {i : T} (hi : i ∈ U) : B.pos i ≠ v := by
  intro eq
  have h := card_eq_zero.mp j.empty
  have x : i ∈ B.here U v := (B.mem_here _ _ _).mpr ⟨hi,eq⟩
  rw [h] at x
  exact notMem_empty i x

theorem sides {i : T} (hi : i ∈ U) :
    B.split e v (B.pos i) ↔ ¬ B.split f v (B.pos i) := by
  have a := (B.mem_incident _ _).mp j.first
  have b := (B.mem_incident _ _).mp j.second
  have r := j.shape.route v j.link.first (B.pos i) (j.shape.placed i) (Ne.symm (j.vanishes hi))
  constructor
  · intro x y
    exact j.separate (r.unique ⟨a.1,a.2,x⟩ ⟨b.1,b.2,y⟩)
  · intro x
    obtain ⟨g,⟨he,hv,hy⟩,_⟩ := r
    have m : g ∈ B.incident v := (B.mem_incident _ _).mpr ⟨he,hv⟩
    simp only [j.incidence,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact hy
    · exact False.elim (x hy)

theorem same {i k : T} (hi : i ∈ U) (hk : k ∈ U) :
    B.split e (B.pos i) (B.pos k) ↔ B.split f (B.pos i) (B.pos k) :=
  opposites _ _ _ _ _ _ (j.sides hi) (j.sides hk)

theorem summed (d : V → Nat) (eq : d e = d f) :
    (∑ g ∈ B.edges, B.len g * d g) = ∑ g ∈ B.edges, (B.concentrate e f).len g * d g := by
  have he := j.link.edge
  have hf : f ∈ B.edges.erase e := mem_erase.mpr
    ⟨Ne.symm j.separate,((B.mem_incident _ _).mp j.second).1⟩
  have rest :
      (∑ g ∈ (B.edges.erase e).erase f, B.len g * d g) =
      ∑ g ∈ (B.edges.erase e).erase f, (B.concentrate e f).len g * d g := by
    apply sum_congr rfl
    intro g hg
    obtain ⟨gf,ge⟩ := mem_erase.mp hg
    simp [concentrate,gf,(mem_erase.mp ge).1]
  rw [← sum_erase_add _ _ he,← sum_erase_add _ _ hf,
      ← sum_erase_add _ (fun g => (B.concentrate e f).len g * d g) he,
      ← sum_erase_add _ (fun g => (B.concentrate e f).len g * d g) hf,
      rest,eq]
  simp [concentrate,Ne.symm j.separate,Nat.add_mul]
  omega

theorem combined : B.Equivalent (B.concentrate e f) U := by
  constructor
  · simpa [lengthSum,concentrate] using j.summed (fun _ => 1) rfl
  · intro i hi k hk
    have h := j.summed (fun g => if B.split g (B.pos i) (B.pos k) then 1 else 0)
      (by simp only [j.same hi hk])
    simpa [distance,metric,concentrate,split,mul_ite] using h

theorem relink : (B.concentrate e f).Link e v (B.opposite v e) :=
  ⟨⟨j.shape.size,j.shape.src_mem,j.shape.dst_mem,j.shape.placed,
    j.shape.colored,j.shape.cuts,j.shape.route⟩, j.link.edge,j.link.ends⟩

theorem reduced_shape : (B.suppress v e f).Shape := j.relink.contracted

theorem equiv : B.Equivalent (B.suppress v e f) U :=
  j.combined.trans (j.relink.equiv (by simp [concentrate]) U)

theorem positive : (B.suppress v e f).Positive := by
  intro g hg
  obtain ⟨ge,mem⟩ := mem_edges.mp hg
  have pos := j.pos _ mem
  change 0 < (B.concentrate e f).len g
  simp only [concentrate,if_neg ge]
  split
  · have := j.pos _ j.link.edge
    omega
  · exact pos

theorem odd (h : B.OddCuts U) : (B.suppress v e f).OddCuts U :=
  j.relink.odd fun g hg _ => h g hg (j.pos _ hg)

theorem kept {x : V} (ne : x ≠ v) :
    (B.suppress v e f).degree x = B.degree x ∧
    (B.suppress v e f).number U x = B.number U x :=
  j.relink.merged j.degree_two j.empty ne

end Junction
end FastLDMI.Numeric.Tree
