import FastLDMI.Global.Finder.Context
import FastLDMI.World.Chart

/-! # Excluding empty coefficients recursively through every physical support -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


/-- A local chart at a leaf or positive interface admits an empty input with
the vertical response. A nonempty input cannot have an empty leading term. -/
structure Firm (k : V) (S : Table V K) : Prop extends S.Good k where
  legal : S.legal ∅
  empty : S.Exact ∅ (Polar.graph ∅ 0)
  clean : ∀ d, S.legal d → ∀ P, S.Exact d P → Shows P ∅ → d = ∅

theorem Firm.hub (h : Firm k S) {p : Arms.Point k K} (a : proposal k S W D p)
    (n : D ≠ ∅) : p.vec k = 0 := by
  by_contra b
  have y := p.ray.tests (r := Star.unitVec K k) |>.mpr (by rw [Star.unit_dot]; exact b)
  have e := y.single p.valid p.ray.line (bot_put ..) (i := k) (by rw [X,top_put]; exact b)
  exact n (h.clean _ a.2.1 _ a.2.2 (by simpa [pattern] using e))

def Honest (P : Input V K) := ∀ d, P.paired id d →
  Reg P.mat d → cost P.pay d = 0 → d = ∅

theorem honest [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {F : Chart T I K} (m : ∀ d, F.tight ∅ d → d = ∅) : Honest (plant F) := by
  intro d j ok x
  obtain ⟨e,rfl⟩ := (paired F d).mp j
  rw [pair_fee] at x
  rw [m _ ⟨⟨empty_subset _,ok⟩,by rw [Chart.gap,sum_empty]; omega⟩]
  simp [axes]

variable {H : Input V K} {q : V → ℤ} {M : Matrix V V K} {e : U → V}
    {o : U} {c : V → Prop}

theorem embedded_pair (d : Finset U) (j : H.paired e d)
    (inj : Function.Injective e) : H.paired id (d.image e) := by
  intro x u
  obtain ⟨i,v,rfl⟩ := mem_image.mp u
  obtain ⟨k,a,p,n⟩ := j _ v
  exact ⟨_,mem_image_of_mem e a,p,fun b => n (inj b)⟩

theorem embedded_clean (v : Honest H) (inj : Function.Injective e) (d : Finset U)
    (j : H.paired e d) (a : Reg (H.mat.submatrix e e) d)
    (b : cost (H.pay ∘ e) d = 0) : d = ∅ := by
  have x := v _ (embedded_pair d j inj)
    ((reg_image (A := H.mat.submatrix e e) inj (fun _ _ _ _ => rfl)).mpr a)
    (by rw [cost,sum_image inj.injOn]; exact b)
  simpa only [image_eq_empty] using x

theorem tile_empty (u : IsUnit (M.submatrix e e).det) (b : Alt H.mat) :
    (H.tile e q M).Exact ∅ (Polar.graph ∅ 0) := by
  have t := vertical_empty (screen_projects _ _) (screen_iso u
    (show Alt (H.mat.submatrix e e) from ⟨fun _ => b.diag _,fun _ _ => b.skew _ _⟩))
  have j := (coord_layer (K := K) ∅ (q ∘ e)).change t.symm (Same.refl _)
  rw [score_eq] at j
  have z : cost (q ∘ e) ∅ = cost (H.pay ∘ e) ∅ := by simp [cost]
  rw [z] at j; exact j

theorem tile_firm (u : IsUnit (M.submatrix e e).det) (b : Alt H.mat) (v : Honest H)
    (inj : Function.Injective e) (good : (H.tile e q M).Good o) : Firm o (H.tile e q M) := by
  refine ⟨good,fun i h => (notMem_empty i h).elim,tile_empty u b,?_⟩
  intro d j P t z
  obtain ⟨a,p⟩ := (good.tight_empty j).mp ⟨P,t,z⟩
  have w := screen_display u
    (show Alt (H.mat.submatrix e e) from ⟨fun _ => b.diag _,fun _ _ => b.skew _ _⟩)
  exact embedded_clean v inj d j ((w.test good.iso _).mp a) p

theorem embedded (b : Alt H.mat) (v : Honest H)
    (face : Face H c k q M) (s : Span c e) (a : e o = k) :
    Firm o (H.tile e q M) :=
  tile_firm (face.unit s) b v s.inj (face.good s _ a)

end
end FastLDMI.Global.Finder
