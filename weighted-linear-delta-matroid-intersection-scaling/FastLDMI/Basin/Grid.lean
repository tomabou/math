import FastLDMI.Basin.Fit

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Basin
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}


namespace Fit
include w

theorem sparse : Sparse q B (A.zone \ (H ∪ t)) δ m :=
  (w.pins.sub sdiff_subset).side w.plan.route.lane.mirror

theorem load (x : blank (erased δ m A.zone) g) :
    (fill a (flat N) g).result = TF.row v g := by
  funext i
  obtain ⟨X,y,j⟩ := w.links.all i
  have u : X.site ∈ TF.sites M := List.mem_map_of_mem y
  exact w.links.fill_at y j (fun _ m => x _ (erased_mono
    (w.plan.route.lane.march.member u).2.1 m))

theorem grid : TF.Grid B A.normal v M (setup a B A (flat N)).result.1 := by
  have z := w.links
  have e := w.march
  have q := w.sparse
  have l := w.calm.alt
  have f := w.load w.zero
  have d := z.table A.pivot
  refine ⟨⟨?_,?_,?_⟩,z.aligned,z.all⟩
  · rintro P X L rfl i b
    change (fill a (flat N) A.normal).result i = _
    rw [f];rfl
  · rintro P X L rfl i b Y y j u
    change (if (cells a A.pivot (flat N) j).base < j.val ∧
        j.val < (cells a A.pivot (flat N) i).base then
      (fill a (flat N) (B (cells a A.pivot (flat N) j).pivot)).result i else 0) = _
    rw [if_pos (d.early z.aligned b y u),d.atCell Y (List.mem_append_left _ y) _ (Band.mem u)]
    exact z.fill_at (X:=X) (by simp) b (early_row q l e y)
  rintro P X L rfl i b j u
  apply d.previous z.aligned z.all b
  exact by_contra fun a => u (if_neg a)

theorem tags : Schedule (M.map band) ((setup a B A (flat N)).result.2.map pair) :=
  schedule ((w.links.table A.pivot).schedule w.links.all)

end Fit


end
end FastLDMI.Basin
