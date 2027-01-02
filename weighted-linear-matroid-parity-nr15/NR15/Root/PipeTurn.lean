import NR15.Root.PipeScene

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pipe
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F : Type} [Field F] {P Q R V H G S T D E : Finset ℕ}
  {i j k l m n : ℕ} {r : ℕ → ℕ}
  {A B C Y : Columns F} {a b c d u v x y : Col F}
open Hall
variable {U W L : Finset ℕ} {X : Columns F} {u₀ : ℕ → ℕ}

def turn (B C : Columns F) (E : Finset ℕ) : Columns F :=
  fun i => if i ∈ E then C i else B i

def Routed (P V E : Finset ℕ) (r m : ℕ → ℕ) (C : Columns F) :=
  ∀ i ∈ E, ∀ j ∈ P ∩ V, C i = Pi.single j (-1) → r j = j ∧ m j = m i

variable (w : Slice R V A a b U W B c d H r)
    (p : Best R (Pair V A a b) P)
    (t : Tilt.Turn R V A C P E (fun _ => 0))
include w p t

theorem Slice.switched : E ⊆ H :=
  (w.light.turn t (w.light.active w.logical p.sub p.ok)).1

theorem Slice.inW : E ⊆ W := by
  intro i m
  have y : i ∈ plus r (V ∩ H) := more (mem_inter.mpr ⟨t.transit m,w.switched p t m⟩)
  exact (mem_inter.mp (w.cols.symm.subset y)).1

theorem Slice.moved (v : Routed P V E r u₀ C) :
    Tilt.Turn U W B (turn B C E) (plus r P) E u₀ := by
  have h := w.light.active w.logical p.sub p.ok
  refine ⟨disjoint_left.mpr (fun _ m n => disjoint_left.mp t.sep
    ((w.trial.real h (w.switched p t n)).mp m) n),w.inW p t,fun _ m => ite_eq_right m,?_⟩
  intro i m
  obtain ⟨j,q,y,_,z,g⟩ := t.change _ m
  obtain ⟨u,d₀⟩ := mem_inter.mp q
  have a₀ := mem_inter.mpr ⟨d₀,h u⟩
  have b₀ := mem_inter.mpr ⟨t.transit m,w.switched p t m⟩
  have e₀ := (mem_inter.mp (w.cols.symm.subset (more a₀))).1
  refine ⟨_,mem_inter.mpr ⟨more u,e₀⟩,y,(v _ m _ q g).2,?_,(ite_eq_left m).trans g⟩
  intro k s
  by_cases n : k ∈ plus r H
  · have x := w.trial.flow _ a₀
    have y := w.trial.flow _ b₀
    have eq (l) (f : l ∈ H) : B j (r l) = B i (r l) := by
      rw [x.copy _ f,y.copy _ f,z _ (w.light.sub f)]
    rcases mem_plus.mp n with a|⟨k',a,rfl⟩
    · by_cases g : r k = k
      · simpa only [g] using eq _ a
      rw [x.blank _ a g,y.blank _ a g]
    exact eq _ a
  exact (w.front.cross _ (w.cols.symm.subset (more a₀)) _ s n).trans
    (w.front.cross _ (w.cols.symm.subset (more b₀)) _ s n).symm

end NR15.Root.Pipe
