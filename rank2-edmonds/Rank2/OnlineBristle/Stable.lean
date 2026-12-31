import Rank2.OnlineThin.Grant
import Rank2.UniformForest.Pattern

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest OnlineThin
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


open UniformForest
variable [Field K] [DecidableEq K] {x : A K} {h : K → ℕ} {p : Select A I} {α : Type}
    {f : α → I} {r : Run (Reply (fun _ : I => A) f K)}

/-- All paths finish by yielding the same register bundle together
with a label. The property is required on arbitrary field inputs. -/
def Stable (p : Select A I) := ∀ (K : Type) [Field K] [DecidableEq K] (h : K → ℕ)
    (x : A K), ∃ w t i, Trace h p x w t (.send i x)

theorem Stable.atom (i : I) : Stable (Flow.label (A:=A) i) :=
  fun _ _ _ h x => ⟨0,0,i,Trace.label h x i⟩

theorem Stable.forward (n : ℕ) (hp : Stable p) : Stable (grant n p) := by
  intro K _ _ h x
  obtain ⟨w,t,i,ht⟩ := hp K h x
  exact ⟨_,_,_,grant_trace n ht⟩

theorem Stable.forbid (hp : Stable p) (ht : Trace h p x w H .fail) : False := by
  obtain ⟨u,t,i,hi⟩ := hp K h x
  have hv := congrArg Run.val ((ht UnitW Flag (.flag false)
    (fun _ => .flag true) ()).symm.trans (hi UnitW Flag (.flag false) (fun _ => .flag true) ()))
  exact Bool.false_ne_true hv

theorem Stable.preserve {i : I} {y : A K}
    (hp : Stable p) (ht : Trace h p x w H (.send i y)) : y = x := by
  obtain ⟨u,t,j,hj⟩ := hp K h x
  exact congrArg Run.val ((ht A A .arg (fun _ => .snd) x).symm.trans
    (hj A A .arg (fun _ => .snd) x))

def unpack (z : α) (r : Run (Reply (fun _ : I => A) f K)) : Run α :=
  ⟨match r.val with | none => z | some t => t.1,r.work+16,r.peak⟩

theorem unpack_ok (z : α) (hp : Stable p) (hr : Played N c a h p x f r) :
    UniformForest.Names N c (a+1) h p x (f (unpack z r).val) (unpack z r) := by
  cases hr with
  | fail _ ht _ => exact (hp.forbid ht).elim
  | @send w v t y he ht _ hw =>
    have hy := hp.preserve ht
    subst y
    simp only [unpack,he]
    exact ⟨w,ht,hw.charge (by decide)⟩

@[macro_inline] def harvest (z : α) (hp : Stable p) (e : FF' p f c a) :
    Marks p f c (a+1) where
  run h x := unpack z (e.run h x)
  ok := fun h _ _ hx => unpack_ok z hp (e.ok h hx)
  same := by
    intro K _ _ h g x
    simp only [Online.Same,unpack,(e.same h g x).1,(e.same h g x).2,and_self]

end Rank2.OnlineBristle

