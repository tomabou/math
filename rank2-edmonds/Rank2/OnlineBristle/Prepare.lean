import Rank2.OnlineBristle.Physical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Forest.Space UniformForest UniformForest.Queue Internal Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


universe u
variable {ι : Type u} {V : ι → Wire} {f : Flow A V} {view : I → ι}

@[macro_inline] def billed (m : ℕ) (t : Unit → Description)
    (hw : (t ()).work+16 ≤ 16384*(m+1))
    (e : ∀ d : Wire, d = (t ()).out → FF' f view c b) : FF' f view c (b+(m+1)) where
  run h x :=
    let u := t ()
    let v := (e u.out rfl).run h x
    ⟨v.val,u.work+16+v.work,v.peak⟩
  ok := by
    intro K _ _ N h x y hx
    cases (e _ rfl).ok h hx with
    | fail he hv hh => exact .fail he hv (paid hh hw)
    | send he hv hr hh => exact .send he hv hr (paid hh hw)
  same := by
    intro K _ _ h g x
    have hs := (e _ rfl).same h g x
    exact ⟨hs.1,congrArg ((t ()).work+16+·) hs.2⟩

@[macro_inline] def prepare (s : Shape m)
    (g : Guard (ℕ → Wire)) (h : Matrices g.spec)
    (e : ∀ d : Wire, d = OnlineBundle.tree g.spec (OnlineFast.depth 2 m) 0 →
      FF' f view c b) : FF' f view c (b+(m+1)) := by
  obtain ⟨ht,hw⟩ := described g h s.height s.size 0 s.seq
  refine billed m (fun _ => describe g h s.height s.size 0) ?_ (fun d hd =>
    e d (hd.trans (ht.trans (by rw [s.heq]))))
  have hh : s.size ≤ 2*(m+1) := by rw [s.seq,s.heq];exact (OnlineShelf.bounds m).2
  omega

variable {p : ℕ} {Y : Memory m p} {r : Bristle.Index Y} {S : Finset Y.nodes}

@[macro_inline] def formed (s : Shape m)
    (e : ∀ d : Wire, d = OnlineShelf.Cells Y r S → FF' f view c b) :
    FF' f view c (b+(m+1)) :=
  Guard.call (P:=fun g : ℕ → Wire =>
    Matrices g → (∀ d : Wire, d = OnlineBundle.tree g (OnlineFast.depth 2 m) 0 →
      FF' f view c b) → FF' f view c (b+(m+1))) (prepare s)
    _ (all_matrices Y r S) e

end Rank2.OnlineBristle

