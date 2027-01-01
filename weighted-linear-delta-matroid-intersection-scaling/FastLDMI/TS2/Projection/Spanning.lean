import FastLDMI.TS2.Projection.Valid

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Projection

open Compress Port
variable {V U K : Type} [DecidableEq V] [DecidableEq U] [Field K] [Fintype V] [Fintype U]
    {s : Slots V} {t : Slots U} {g : U → U} {e : U → V} {π : V → U}
    {B β : Matrix V V K} {A : Matrix U U K} {f y x : V → K} {r : U → K}
    {D R J : Finset V} {d b : Finset U} {w : V → ℕ} {p i j h : V} {k l : U}

namespace Scope
variable (z : Scope e s t D)
include z

theorem mem : i ∈ D ↔ ∃ j, e j = i := by rw [←z.image];simp

theorem here (i) : e i ∈ D := z.mem.mpr ⟨i,rfl⟩

theorem sub (d : Finset U) : d.image e ⊆ D := by
  rw [←z.image]
  exact image_subset_image (subset_univ _)

theorem preimage (j : J ⊆ D) : ∃ b : Finset U, b.image e = J := by
  refine ⟨univ.filter (fun i => e i ∈ J),?_⟩
  ext i
  rw [mem_image]
  constructor
  · rintro ⟨k,v,rfl⟩;exact (mem_filter.mp v).2
  intro m
  obtain ⟨k,rfl⟩ := z.mem.mp (j m)
  exact ⟨k,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩

end Scope

theorem source (a : Skeleton s h R w B f β) (z : Scope e s t (Core s h R)) :
    f ∘ e ≠ 0 := by
  intro b
  have q (i) (m : i ∈ Core s h R) : f i = 0 := by
    obtain ⟨k,rfl⟩ := z.mem.mp m
    exact congrFun b k
  apply a.source
  funext i
  by_cases m : i ∈ Core s h R
  · exact q _ m
  rw [(a.build i m).source]
  exact sum_eq_zero fun j v => by rw [q j (mem_union_right _ v),mul_zero]

theorem total (a : Skeleton s h R w B f β) (z : Scope e s (slots g) (Core s h R)) :
    (slots g).Total (B.submatrix e e) (f ∘ e) := by
  have k := z.pure (z.isvalid a.toValid) a.toTotal
  refine ⟨k,z.all,source a z,?_⟩
  intro r y
  let u (i : V) := ∑ j : U, if e j = i then r j else 0
  let x (i : V) := if i ∈ Core s h R then u i else ∑ j ∈ R, β i j * u j
  have p : x ∘ e = r := by
    funext i
    simp [x,z.here,u,z.inj.eq_iff]
  have n : ∀ d ⊆ Core s h R, ¬s.Success B f d x := by
    intro d m c
    obtain ⟨b,rfl⟩ := z.preimage m
    have l := (z.success B f x b).mpr c
    rw [p] at l
    exact y b ⟨by rw [z.all];exact subset_univ _,(pairProbe.mp l).1⟩ l
  have e' : ∀ d, s.Allowed d → ¬s.Success B f d x := by
    intro d v t'
    by_cases m : d ⊆ Core s h R
    · exact n _ m t'
    obtain ⟨i,w,l⟩ := not_subset.mp m
    obtain ⟨J,h',rfl⟩ := peel v.2 w (off_core.mp l).1
    have c := ((a.alone h' l (fun _ u _ => n _ (h'.core u))).mp t').2
    apply c
    have eq (j) (o : j ∈ R) : x j = u j := if_pos (mem_union_right _ o)
    rw [drift,show x i = _ from if_neg l]
    exact sub_eq_zero.mpr (sum_congr rfl fun j m => by rw [eq _ m])
  obtain ⟨b,y'⟩ := a.spans x e'
  exact ⟨b,by rw [←p,y'];rfl⟩

end Projection

end
end FastLDMI.TS2
