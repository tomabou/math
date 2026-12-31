import Rank2.OnlineBatch.Scatter
import Rank2.Large.Repivot

/-! Extract local blocks using the measured ordinal and both address
dictionaries. Neither axis is searched repeatedly from scratch. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Atlas
open Large Listing
variable {m c : ℕ} {G : Finset (Fin m)}
    {I J : Type} [Fintype I] [Fintype J] [Address I] [Address J] [Listing I]

@[macro_inline] def slice (t : Atlas G) (f : I → J)
    (hc : limit m+fee I+10 ≤ c := by decide) :
    EC (Code.getRows f t.logical.outer) c (fee I+1) := by
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  have hfee : Listing.fee (Line G.card) = 3 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  refine EC.tab (a:=fee (Line G.card)+1) (fun i =>
    EC.tab (a:=limit m+0+1) (fun j => ?_) (by omega)) (by omega)
  exact t.outer (c:=c) (a:=0) j (fun y => Code.get .arg (f i) y) (fun _ => by emit_ec)

@[macro_inline] def block (t : Atlas G) (hc : 2*limit m+12 ≤ c := by decide) :
    EC (Code.getRows t.logical.outer t.logical.outer) c 4 := by
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  have hfee : Listing.fee (Line G.card) = 3 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  refine EC.mono (a:=fee (Line G.card)+1) ?_ le_rfl (by omega)
  refine EC.tab (a:=limit m+(fee (Line G.card)+1)+1) (fun i => ?_) (by omega)
  refine t.outer i (fun x => Code.tab fun j => Code.get .arg x (t.logical.outer j)) ?_
  intro x
  refine EC.tab (a:=limit m+0+1) (fun j => ?_) (by omega)
  exact t.outer (c:=c) (a:=0) j (fun y => Code.get .arg x y) (fun _ => by emit_ec)

end Rank2.Online.Batch.Atlas
