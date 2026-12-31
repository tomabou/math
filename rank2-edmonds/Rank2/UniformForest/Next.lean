import Rank2.UniformForest.State

/-! End-to-end memory update from the BFS response and completed
test outputs. In particular, the old stamps stay at their original
physical addresses until all pointer reads have finished. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Forest.Bfs
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {d : Sheet m} {r : P.Nodes} {v : Fin m}

open Circuit
variable {B D W : Support m}
variable {e : Notes m p} {j : Bits m} {S : Y.Stamps} {c : Y.nodes → Bool}

namespace State
variable {u : Feedback m p} {f : Scan.Frames m}

@[macro_inline] def next (d : Sheet m) (e : Notes m p) (u : Feedback m p)
    (f : Scan.Frames m) (hd : Describes d Y) (he : Coded P.S e)
    (hu : u.Correct z a) (hf : Decoded P f) : Run (State m p) :=
  let r := u.events f
  let t := r.val.rebuild d
  let y := conserve d e u.report f
  let hr := Feedback.events_ok hu hf
  let ht := Events.rebuild_ok hd hr.val
  let hy := conserve_ok hd he hu.report hf a
  ⟨bundle t.val y.val (plain_contract z a) ht.val hy.val,
    r.work+t.work+y.work+32,max r.peak (max t.peak y.peak)⟩

theorem next_ok (hd : Describes d Y) (he : Coded P.S e)
    (hu : u.Correct z a) (hf : Decoded P f) :
    Post (next d e u f hd he hu hf) (320*(m+1)) 0
      (fun s => s.model = Draft.contract z a) := by
  have hr := Feedback.events_ok hu hf
  have ht := Events.rebuild_ok hd hr.val
  have hy := conserve_ok hd he hu.report hf a
  refine ⟨model_bundle (plain_contract z a) ht.val hy.val,?_,
    max_le hr.peak (max_le ht.peak hy.peak)⟩
  have h := Nat.add_le_add (Nat.add_le_add hr.work ht.work) hy.work
  exact (Nat.add_le_add_right h 32).trans (by unfold Events.rebuildW fillW;omega)

end State
end Rank2.UniformForest
