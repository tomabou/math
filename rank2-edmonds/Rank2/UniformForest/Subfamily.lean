import Rank2.UniformForest.Before
import Rank2.UniformForest.Members

/-! Build the list and inverse positions for any subfamily of the
old trees given by a marked-root mask. Only the proof that a dense
index labels a particular abstract node uses a choice. The table and
every vertex at every index are computed before making that choice. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Forest.Bfs
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {d : Sheet m} {r : P.Nodes} {v : Fin m}

variable {O : Memory m p} {H : Tracks O Y} {S : Finset Y.nodes}
    {i : O.nodes} {j : Y.nodes}
open Slots

structure Subfamily (Y : Memory m p) (S : Finset Y.nodes) (d : Book m 1) : Prop where
  valid : d.Valid
  marks : ∀ v, d.owners.get v = some 0 ↔ ∃ i ∈ S, atRoot Y i = v

namespace Subfamily
variable {b : Book m 1} (h : Subfamily Y S b)

def order : Fin (b.count 0) ↪ Fin m := h.valid.embedding 0

theorem listed (k : Fin (b.count 0)) : ∃ i ∈ S, atRoot Y i = h.order k :=
  (h.marks _).mp (h.valid.belongs 0 k).1

theorem lists (i : ↥S) : ∃ k, h.order k = atRoot Y i.val :=
  h.valid.occurrence 0 ((h.marks _).mpr ⟨i.val,i.property,rfl⟩)

noncomputable def label (k : Fin (b.count 0)) : ↥S :=
  ⟨(h.listed k).choose,(h.listed k).choose_spec.1⟩

theorem label_root (k : Fin (b.count 0)) : atRoot Y (h.label k).val = h.order k :=
  (h.listed k).choose_spec.2

theorem bijection : Function.Bijective h.label := by
  refine ⟨fun i j e => h.order.injective ?_,fun i => ?_⟩
  · rw [← h.label_root,← h.label_root,e]
  · obtain ⟨k,hk⟩ := h.lists i
    exact ⟨k,Subtype.ext (distinct_roots Y ((h.label_root k).trans hk))⟩

noncomputable def equiv : Fin (b.count 0) ≃ ↥S :=
  Equiv.ofBijective h.label h.bijection

include h in
theorem number : b.count 0 = S.card := by
  simpa using Fintype.card_congr h.equiv

theorem index (i : ↥S) :
    (b.find 0 (atRoot Y i.val)).val = some (h.equiv.symm i).val := by
  let k := h.equiv.symm i
  have he : h.order k = atRoot Y i.val := by
    rw [← h.label_root]
    exact congrArg (fun j : ↥S => atRoot Y j.val) (h.equiv.apply_symm_apply i)
  rw [← he]
  exact (h.valid.belongs _ _).2

def build (m : ℕ) (f : Fin m → Run Bool) : Run (Book m 1) :=
  pass (fill fun v => pass (f v) fun h => .step (if h then some 0 else none) 5) Slots.build

def buildW (m w : ℕ) := fillW m (w+4+5) + 4 + Slots.buildW m 1

theorem built {f : Fin m → Run Bool} (hf : ∀ v, Post (f v) w 0
    (fun h => h = true ↔ ∃ i ∈ S, atRoot Y i = v)) :
    Post (build m f) (buildW m w) 0 (Subfamily Y S) := by
  let g := fun v => pass (f v) fun h => .step (if h then some (0 : Fin 1) else none) 5
  have hh := fill_ok (f:=g) (w:=w+4+5) (b:=0)
    (P:=fun v t => t=some 0 ↔ ∃ i ∈ S, atRoot Y i = v)
    (fun v => (hf v).pass (w':=5) (b':=0) fun h he =>
      ⟨by simp [Run.step,he],le_rfl,le_rfl⟩)
  refine hh.pass (f:=Slots.build) (w':=Slots.buildW m 1) (b':=0) (fun t ht => ?_)
  exact ((build_ok t).imp (by rintro d ⟨h,hv⟩;exact ⟨hv,by rwa [h]⟩))

end Subfamily
end Rank2.UniformForest
