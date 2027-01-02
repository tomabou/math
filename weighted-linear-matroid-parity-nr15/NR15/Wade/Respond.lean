import NR15.Wade.Duo
import NR15.Wade.Embed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Wade

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge NR53.Wedge.Spin.Crop
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Crag
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)
variable {F : Type} [Field F] [DecidableEq F] {n m a b k l t : ℕ}
  {e : Fin m ↪ Fin n} {i j z : Fin m}
  {p p' q q' : Pile F} {x y : Cabinet F} {r : Fin n → Fin n} {s : Fin m → Fin m}
  {A N : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {D : Plate F n} {E : Plate F m} {L G : Set (Fin m)}
  {u v : Fin n → Fin n → F} {u' v' : Fin m → Fin m → F}
  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}

theorem responds (q : Tree B s h' j L v') (t : Tree A r h (e j) (e '' L) v)
    (g : ∀ i ∈ L, Bridge e (h (e i)) (h' i)) :
    ∀ i ∈ L, v (e i) = incl F e (v' i) := by
  induction q generalizing h v with
  | @leaf h' j L u a _ d _ w =>
    cases t with
    | leaf _ _ _ _ y =>
      intro i m
      rw [y (e i) ⟨i,m,rfl⟩,w i m,incl_axis]
    | node _ _ _ f =>
      exact False.elim (((g j a).size.trans (d j a)).not_gt (f.exists_at _ ⟨j,a,rfl⟩))
  | @node h' j L w w₁ E o b c q y _ u ih =>
    cases t with
    | leaf _ _ d =>
      exact False.elim (((g j o).size.symm.trans (d _ ⟨j,o,rfl⟩)).not_gt (q.exists_at _ o))
    | @node _ _ _ _ v₁ D _ _ c' p y' _ t' =>
      have z := duo p q g
      intro i m
      obtain ⟨t₀,a₀⟩ := z.region c' c (b _ m)
      have tr := y' _ t₀
      rw [a₀] at tr
      have d := ih _ (b _ m) tr (fun i w => z.next i (c _ (b _ m) w)) i rfl
      rw [t' _ ⟨i,m,rfl⟩,u i m,d]
      apply wideEq (X:=(D.lift (e j)).comp (incl F e)) (Y:=(incl F e).comp (E.lift j))
        (((y _ (b _ m)).local_row _ rfl).widen (c _ (b _ m)))
      intro k l
      simp only [LinearMap.comp_apply,incl_axis,Plate.axis_at,map_add,map_smul,z.scalar k l]

end NR15.Wade
