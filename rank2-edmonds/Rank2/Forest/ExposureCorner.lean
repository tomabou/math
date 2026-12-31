import Rank2.Forest.ExposureSides

/-! Descent to a corner of the error table. The three smaller
corners vanish by construction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)

variable {X Y T V : Set (Fin m)}


structure Corner (W : Cells m K) (x r u t k l : Fin m) : Prop where
  ku : Edge W k u
  tl : Edge W t l
  bad : ¬FitsCells W x r u t
  kt : FitsCells W x r k t
  ul : FitsCells W x r u l
  kl : FitsCells W x r k l

theorem corner (hg : Good W) (hf : Edge W x r)
    (hX : Star.Spread (Edge W) X) (hY : Star.Spread (Edge W) Y)
    (hx : x ∈ X) (hr : r ∈ Y) (hu : u ∈ X) (ht : t ∈ Y)
    (ho : ¬FitsCells W x r u t) :
    ∃ i ∈ X, ∃ j ∈ Y, ∃ k ∈ X, ∃ l ∈ Y, Corner W x r i j k l := by
  let T := {j | j ∈ Y ∧ ∃ i ∈ X, ¬FitsCells W x r i j}
  have hn : T ≠ Y := by
    intro e
    obtain ⟨i,_,hi⟩ := (show r ∈ T by rwa [e]).2
    exact hi (hg.col_self hf i)
  obtain ⟨j,hj,l,hl,e⟩ := hY.edge (show T ⊆ Y from fun _ h => h.1) ⟨t,ht,u,hu,ho⟩ hn
  have hv (i) (hi : i ∈ X) : FitsCells W x r i l :=
    Classical.byContradiction fun h => hl.2 ⟨hl.1,i,hi,h⟩
  let U := {i | i ∈ X ∧ ¬FitsCells W x r i j}
  have hn' : U ≠ X := by
    intro h
    exact (show x ∈ U by rwa [h]).2 (hg.row_self hf j)
  obtain ⟨i,hi,k,hk,g⟩ := hX.edge (show U ⊆ X from fun _ h => h.1) hj.2 hn'
  refine ⟨i,hi.1,j,hj.1,k,hk.1,l,hl.1,hg.reverse g,e,hi.2,?_,hv i hi.1,hv k hk.1⟩
  by_contra h
  exact hk.2 ⟨hk.1,h⟩

theorem Good.conflict (hg : Good W) (hf : Fork W x y r)
    (hd : defect W y u ≠ 0) (hn : ¬FitsCells W x r u t) (he : Edge W y t) :
    ¬(Edge W u t ∧ Edge W u r ∧ Edge W x t) := by
  rintro ⟨et,er,ex⟩
  have h := hg.fork hf.right er hd
  exact hn (hg.via hf.left (hg.fits h he et) (hg.fits hf.swap he ex))

theorem Good.violation (hg : Good W) (hf : Fork W x y r)
    (hd : defect W y u ≠ 0) (hn : ¬FitsCells W x r u t) (he : Edge W y t)
    (hp : Edge W u t ∨ (Edge W u r ∧ Edge W x t)) :
    ¬(Edge W u t ↔ Edge W u r ∧ Edge W x t) := by
  intro e
  exact hg.conflict hf hd hn he ⟨hp.elim id e.mpr,hp.elim e.mp id⟩

end Rank2.Expose

