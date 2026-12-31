import Rank2.UniformForest.Events

/-! Executable successor headers. At most 64 word accesses, branches
and record fields per vertex, with a further 64 for small local
temporaries and calls. All dependent specifications are erased. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Forest.Bfs
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {d : Sheet m} {r : P.Nodes} {v : Fin m}


namespace Events
variable {e : Events m}

def rebuild (e : Events m) (d : Sheet m) : Run (Sheet m) :=
  pass (fill fun v => .step (row e d v) 128) (fun rows => .step ⟨some rows⟩ 3)

def rebuildW (m : ℕ) := fillW m 128 + 4 + 3

theorem rebuild_ok (hu : Describes d Y) (he : e.Observed z a) :
    Post (e.rebuild d) (rebuildW m) 0 (fun d' => Describes d' (Draft.contract z a)) := by
  have hf := fill_ok (f:=fun v => Run.step (e.row d v) 128) (w:=128) (b:=0)
    (P:=fun v t => t=e.row d v) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  exact hf.pass (w':=3) (b':=0) fun _ ht => ⟨describes hu he ht,le_rfl,le_rfl⟩

@[macro_inline] def install (e : Events m) (d : Sheet m)
    (hu : Describes d Y) (he : e.Observed z a) : Run (Saved m p) :=
  let t := rebuild e d
  ⟨Saved.ofRaw t.val (Draft.contract z a) (plain_contract z a) (rebuild_ok hu he).val,
    t.work+2,t.peak⟩

theorem install_ok (hu : Describes d Y) (he : e.Observed z a) :
    Post (e.install d hu he) (160*(m+1)) 0
      (fun u => u.model = Draft.contract z a) := by
  have h := rebuild_ok hu he
  refine ⟨?_,?_,h.peak⟩
  · exact Saved.model_ofRaw _ _ _ h.val
  · have ht := h.work
    change (e.rebuild d).work+2 ≤ 160*(m+1)
    unfold rebuildW fillW at ht
    omega

end Events

namespace Saved

theorem updated {u : Saved m p} (c : u.model.Change) (hc : Memory.Preserves c) :
    Describes u.data (Memory.promote c hc) where
  live := u.ok.live
  name := u.ok.name
  parent := u.ok.parent
  frozen := u.ok.frozen
  selected := u.ok.selected
  pivot := u.ok.pivot

@[macro_inline] def promote (u : Saved m p) (c : u.model.Change) (hc : Memory.Preserves c) :
    Saved m p :=
  ofRaw u.data (Memory.promote c hc) (u.label.plain.promote c hc) (updated c hc)

@[simp] theorem model_promote (u : Saved m p) (c : u.model.Change) (hc : Memory.Preserves c) :
    (u.promote c hc).model = Memory.promote c hc := model_ofRaw ..

theorem promote_data (u : Saved m p) (c : u.model.Change) (hc : Memory.Preserves c) :
    (u.promote c hc).data = u.data := rfl

end Saved
end Rank2.UniformForest
