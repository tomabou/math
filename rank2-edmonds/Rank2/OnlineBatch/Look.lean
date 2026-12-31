import Rank2.OnlineBatch.IndexCode
import Rank2.Large.Neighborhood

/-! Both tags and class numbers are read-only projections. Repeated probes
are charged for every access to the corresponding persistent table. -/
set_option autoImplicit false
namespace Rank2.Online
open Large Listing
variable {X U T C J : Type} {A B : Wire} {l c a : ℕ}
    [Fintype X] [Address X] [Fintype U] [Address U] [Listing U]
    [Fintype T] [Address T] [Fintype C] [Address C] [Listing C]

@[macro_inline] def Reader.useEq {p : Code A B} (d : Reader X J) (i : X)
    (e : ∀ j, j=d.view i → EC p c a) :
    EC p c (limit (Fintype.card X)+a+1) :=
  EC.fetch (fun _ => d.read i) rfl (d.work i) (d.peak i) e

namespace Batch

structure Signs (X T C : Type) [Fintype X] where
  tag : Reader X T
  colour : Reader X C

def Signs.logical (M : Signs X T C) : Marking X T C :=
  ⟨M.tag.view,M.colour.view⟩

namespace Signs

@[macro_inline] def locate (M : Signs X T C) (x : X) (j : C) (b : Bool) (i : U)
    (hc : 5 ≤ c := by decide) :
    EC (Look.locate M.logical x j b i) c (limit (Fintype.card X)+1) := by
  refine M.tag.useEq (a:=0) x ?_
  intro t ht
  dsimp only [Look.locate,logical]
  rw [← ht]
  emit_ec

@[noinline, nospecialize] def mismatch (M : Signs X T C) (k : Keys X U l) (x y : X)
    (i : (C × Bool) × U) (hc : 5 ≤ c := by decide) :
    EC (Look.mismatch k M.logical x y i) c (3*limit (Fintype.card X)+3) := by
  let r := limit (Fintype.card X)
  refine EC.mono (a:=r+(r+(r+0+1)+1)+1) ?_ le_rfl (by unfold r;omega)
  refine M.tag.useEq x (fun u hu => M.tag.useEq y (fun v hv =>
    M.colour.useEq (a:=0) y (fun j hj => ?_)))
  dsimp only [Look.mismatch,logical]
  rw [← hu,← hv,← hj]
  emit_ec

@[noinline, nospecialize] def aligned (M : Signs X T C) (k : Keys X U l) (x y : X)
    (hc : 3*limit (Fintype.card X)+fee C+fee U+20 ≤ c := by decide) :
    EC (Look.aligned k M.logical x y) c 0 := by
  have hf : fee ((C × Bool) × U) = fee C+1+1+fee U+1 := rfl
  refine EC.cond (EC.anyAll (a:=3*limit (Fintype.card X)+3) (fun i => M.mismatch k x y i
    (by omega)) (by omega)) (fun _ => EC.flag false (by omega))
    (fun _ => EC.flag true (by omega)) (by omega)

@[macro_inline] def inspect (M : Signs X T C) (y : X) (i : C)
    (hc : 4 ≤ c := by decide) :
    EC (Look.inspect (U:=U) M.logical y i) c (limit (Fintype.card X)+1) := by
  refine M.colour.useEq (a:=0) y ?_
  intro j hj
  dsimp only [Look.inspect,logical]
  rw [← hj]
  exact EC.cond (EC.atIdx EC.snd _ (by omega))
    (fun _ => EC.matchKey _ _ (by omega)) (fun _ => EC.flag false (by omega)) (by omega)

end Signs
end Batch
end Rank2.Online
