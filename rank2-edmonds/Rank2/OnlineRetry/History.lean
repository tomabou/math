import Rank2.OnlineRetry.Prepare

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRetry
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant Forest.Retry UniformForest
open OnlineAssets OnlinePack OnlineSecant UniformForest.Queue
open UniformDense (Post fill fill_ok)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
    {Y : Memory m p} {D : Depot A m (Channel p) Unit}
    {W : Support m} {L : Layout Y} {o : Ref Y}


structure History (Y : Memory m p) (k : ℕ) where
  src : Guard (Retry.Deck m Y.nodes)
  data : Travel.Deck Y src.spec
  bound : data.extra.length ≤ k*m

noncomputable def History.view (z : History Y k) := z.src.spec

variable {f : Log m} {x : Frame m}

@[macro_inline] def start (Y : Memory m p) (V : Support m) : History Y 0 where
  src := Guard.wrap (seed Y.nodes V)
  data := ⟨V,by rw [Guard.spec_wrap];rfl,[],by rw [Guard.spec_wrap];rfl⟩
  bound := Nat.zero_le _

@[simp] theorem start_eq (Y : Memory m p) (V : Support m) :
    (start Y V).view = seed Y.nodes V := Guard.spec_wrap _

abbrev Extra (m : ℕ) := List (Fin m × Signal m)

def extend (e : Extra m) (x : Frame m) (a : Answers m) : Run (Extra m) :=
  let r := each (fun i => (i,a i)) 64 x.ids
  let t := prepend r.val e
  .step t.val (r.work+t.work+32)

theorem more (z : History Y k) (a : Answers m) (h : Target Y f s z.view.scope x) :
    (extend z.data.extra x a).val =
      (z.view.add (grouped Y f s) (signals (location Y f s) a)).extra.map
        (fun y => (atRoot Y y.1,y.2)) := by
  simp only [extend,Run.step,(prepend_ok _ _).1,(each_ok _ _ _).1,Retry.Deck.add,
    z.data.valid,List.map_append,Bunch.entries,h.ids,List.map_map]
  rfl

theorem extend_size (z : History Y k) (a : Answers m) (h : Target Y f s z.view.scope x) :
    (extend z.data.extra x a).val.length ≤ (k+1)*m := by
  simp only [extend,Run.step,(prepend_ok _ _).1,(each_ok _ _ _).1,
    List.length_append,List.length_map,add_mul,one_mul]
  exact Nat.add_le_add z.bound h.labels

@[macro_inline] def remember (z : History Y k) (a : Answers m)
    (h : Target Y f s z.view.scope x) : Run (History Y (k+1)) :=
  let r := extend z.data.extra x a
  let d := Guard.wrap (z.view.add (grouped Y f s) (signals (location Y f s) a))
  .step ⟨d,⟨x.span,by unfold d;rw [Guard.spec_wrap];exact h.area,r.val,
    by unfold d;rw [Guard.spec_wrap];exact more z a h⟩,extend_size z a h⟩ (r.work+32)

theorem remembered (z : History Y k) (a : Answers m) (h : Target Y f s z.view.scope x) :
    Post (remember z a h) (96*m+8*(k*m)+128) 0
      (fun b => b.view = z.view.add (grouped Y f s) (signals (location Y f s) a)) := by
  refine ⟨Guard.spec_wrap _,?_,le_rfl⟩
  simp only [remember,Run.step,extend,(prepend_ok _ _).2,(each_ok _ _ _).2]
  have := h.labels
  have := z.bound
  omega

end Rank2.OnlineRetry

