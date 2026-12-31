import Rank2.UniformForest.State

/-! Updating protected components does not touch the header array.
Only one pass through the candidate certificates is required. -/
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

def upgrade (e : Notes m p) (r : Reports m p) : Run (Notes m p) :=
  fill fun v => .step ((r.get v).elim (e.get v) Note.inner) 20

def Changes (Y : Memory m p) (c : Y.Change) (r : Reports m p) :=
  ∀ i, OrBlank (c i) (r.get (atRoot Y i))

theorem replace_ok {r : Reports m p} {c : Y.Change} (he : Coded (Y:=Y) Y.stamp e)
    (hr : Changes Y c r) (hc : Memory.Preserves c) :
    Post (upgrade e r) (fillW m 20) 0
      (Coded (Y:=Memory.promote c hc) (Memory.promote c hc).stamp) := by
  refine (fill_ok (f:=fun v => Run.step ((r.get v).elim (e.get v) Note.inner) 20)
    (w:=20) (b:=0) (P:=fun v t => t=(r.get v).elim (e.get v) Note.inner)
    (fun _ => ⟨rfl,le_rfl,le_rfl⟩)).imp ?_
  intro t ht i
  change Matches ((c i).elim (Y.stamp i) Stamp.inner) (t.get (atRoot Y i))
  rw [ht]
  have h := hr i
  cases hx : c i with
  | some s =>
    rw [hx] at h
    obtain ⟨b,hb,hb'⟩ := h
    rw [hb]
    exact ⟨b,rfl,hb'⟩
  | none =>
    rw [hx] at h
    rw [show r.get (atRoot Y i) = none from h]
    exact he _

@[macro_inline] def promoted (s : State m p) (r : Reports m p) {c : s.model.Change}
    (hr : Changes s.model c r) (hc : Memory.Preserves c) : Run (State m p) :=
  let t := upgrade s.notes r
  let hp := s.saved.label.plain.promote c hc
  ⟨bundle s.saved.data t.val hp (Saved.updated (u:=s.saved) c hc)
    (replace_ok s.coded hr hc).val,t.work+8,t.peak⟩

theorem promoted_ok (s : State m p) (r : Reports m p) {c : s.model.Change}
    (hr : Changes s.model c r) (hc : Memory.Preserves c) :
    Post (promoted s r hr hc) (48*(m+1)) 0 (fun t => t.model = Memory.promote c hc) := by
  have h := replace_ok s.coded hr hc
  refine ⟨model_bundle (s.saved.label.plain.promote c hc) (Saved.updated (u:=s.saved) c hc)
    h.val,?_,h.peak⟩
  exact (Nat.add_le_add_right h.work 8).trans (by unfold fillW;omega)

end State
end Rank2.UniformForest
