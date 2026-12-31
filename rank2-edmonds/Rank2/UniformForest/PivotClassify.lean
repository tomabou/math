import Rank2.UniformForest.Pivot
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical


open OnlineRename Link
variable {e : Departure s} {D : Swing e} {H : Draft.Shape e.flight.ledger}


open OnlineSchedule OnlineAssets
namespace Handover
variable {B₀ : Berth m p} {q u : Thin.Choice (Fin p)} {l : Thin.Choice (Line m)}
    {g : Curtain D.Z (Swing.pivot s l)}

namespace Pivot
universe u
variable {I : Type} {ι : Type u} {α : Type 1} {V : ι → Wire} {z : α → ι}
    {R : Flow A V} {f : I → Line m} {g : I → Line m} {σ : Fin n ≃ I}



def key (f : I → Line m) (i : I) : Fin (2*m) :=
  ⟨Address.key (f i), Address.lt _⟩

theorem key_inj : Function.Injective (key f) ↔ Function.Injective f := by
  refine ⟨fun h i j e => h (Fin.ext (congrArg Address.key e)),?_⟩
  intro h i j e
  exact h (Address.inj (congrArg Fin.val e))

@[macro_inline] def accept (σ : Fin n ≃ I) (g : I → Line m) (h : g = f)
    (v : Directory σ (key g)) (hv : Function.Injective (key g))
    (k : Columns f → GF R z c b) :
    GF R z c (b+Catalog.charge (2*m)+1) := by
  subst f
  let source := v.source hv
  let row := source.row
  have hs : row.val.stream.Sorted (columnKey ∘ g) := row.val.sorted (by
    intro i
    rfl)
  have H := source.built
  exact GF.charge row ⟨H.work,Nat.eq_zero_of_le_zero H.peak⟩
    (k ⟨⟨_,row.val.get⟩,hs,g,fun _ => rfl⟩)

abbrev expense (n m : ℕ) :=
  Catalog.charge (2*m)+1+sweepW (2*m) 18+1+stageW n (2*m)+1

@[macro_inline] def test (σ : Fin n ≃ I) (g : I → Line m) (h : g = f)
    (k : Columns f → Function.Injective f → GF R z c b)
    (l : ¬Function.Injective f → GF R z c b) :
    GF R z c (b+expense n m) := by
  let v := prepare σ (key g)
  let r := v.val.check
  let x := v.val.checked
  have hf : Function.Injective (key g) ↔ Function.Injective f := by
    rw [key_inj,h]
  unfold expense
  refine (GF.charge v (stage_ok σ (key g))
    (GF.charge r (b:=sweepW (2*m) 18)
      ⟨x.work,Nat.eq_zero_of_le_zero x.peak⟩
      (t:=b+Catalog.charge (2*m)+1) ?_)).mono le_rfl (by omega)
  if hv : r.val then
    exact accept σ g h v.val (x.val.mp hv) (fun y => k y (hf.mp (x.val.mp hv)))
  else
    exact (l (mt (x.val.trans hf).mpr hv)).mono le_rfl (by omega)

theorem price (h : n ≤ 4*width m) : expense n m ≤ 4096*(m+1) := by
  unfold width at h
  unfold expense Catalog.charge sweepW stageW Slots.buildW fillW
  omega

end Pivot

end Handover
end Rank2.UniformForest.Interior
