import Rank2.UniformForest.Marks
import Rank2.Forest.TotalTest

/-! Each independently scheduled job returns an explicit success tag.
This allows a pass over physical roots, including failed tests. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N c : ℕ}
    {A : Wire} {x : A K} {y : Storage A K}
    {I J : Type} {view : α → I} {i : I} {f : Select A I}
    {v : Run α}

namespace Trace

theorem caught {z : A K} (ht : Trace h f x w b (.send i z)) :
    Trace h f.attempt x w b (.send (some i) x) := by
  intro D B no k u
  have := ht (Both D A) B (k none) (fun j => .seq .fst (k (some j))) (u,x)
  simpa only [Flow.attempt,Code.run,Run.bind,Run.pure,zero_add,Nat.zero_max,
    Outcome.follow] using this

theorem absent (ht : Trace h f x w b .fail) :
    Trace h f.attempt x w b (.send none x) := by
  intro D B no k u
  have := ht (Both D A) B (k none) (fun j => .seq .fst (k (some j))) (u,x)
  simpa only [Flow.attempt,Code.run,Run.bind,Run.pure,zero_add,Nat.zero_max,
    Outcome.follow] using this

end Trace

@[macro_inline] def attempted (e : FF' f view c b) :
    Marks f.attempt (Option.map view) c (b+1) where
  run h y :=
    let r := e.run h y
    ⟨r.val.map Sigma.fst,r.work+16,r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail hv ht hp =>
      simp only [hv,Option.map_none]
      exact ⟨_,ht.absent,hp.charge (by decide)⟩
    | send hv ht _ hp =>
      simp only [hv,Option.map_some]
      exact ⟨_,ht.caught,hp.charge (by decide)⟩
  same h g y := ⟨by simp only [(e.same h g y).1], by simp only [(e.same h g y).2]⟩

end Rank2.UniformForest
