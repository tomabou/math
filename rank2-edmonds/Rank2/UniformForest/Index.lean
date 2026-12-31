import Rank2.UniformForest.Panel

/-! Finish the online update, enumerate all next components at once
and obtain all inverses. The generated list of components is ordered
by their actual roots. No source-language proof object is an input. -/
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
variable {O : Memory m p} {H : Tracks O Y} {T : Finset Y.nodes}
namespace Step

structure Index (m : ℕ) where
  owners : Slots.Book m m
  roots : Slots.Book m 1

def index (d : Sheet m) : Run (Index m) :=
  pass (pass (fill fun v => .step (d.read v).owner 20) Slots.build) fun u =>
  pass (pass (fill fun v => .step
    (if decide ((d.read v).owner = some v) then some 0 else none) 28) Slots.build) fun r =>
    .step ⟨u,r⟩ 6

structure Indexed (d : Sheet m) (y : Index m) : Prop where
  valid : y.owners.Valid
  owner : ∀ v, y.owners.owners.get v = (d.read v).owner
  validRoots : y.roots.Valid
  roots : ∀ v, y.roots.owners.get v = some 0 ↔ (d.read v).owner = some v

variable {x : Input m p} {t : ScanResult m p} {s : Layout m p} {l : ReportsAt m p}

def indexW (m : ℕ) := Saved.groupedW m + 4 + (Saved.rootsW m + 4 + 6)

theorem index_ok (d : Sheet m) : Post (index d) (indexW m) 0 (Indexed d) := by
  let v := fun i : Fin m => Run.step (d.read i).owner 20
  let r := fun i : Fin m => Run.step
    (if decide ((d.read i).owner = some i) then some (0 : Fin 1) else none) 28
  have h := fill_ok (f:=v) (w:=20) (b:=0)
    (P:=fun i t => t=(d.read i).owner) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  have g := fill_ok (f:=r) (w:=28) (b:=0)
    (P:=fun i t => t=some 0 ↔ (d.read i).owner = some i)
    (fun i => ⟨by simp [r,Run.step],le_rfl,le_rfl⟩)
  have hv := Slots.build_ok (fill v).val
  have hr := Slots.build_ok (fill r).val
  refine ⟨⟨hv.val.2,?_,hr.val.2,?_⟩,?_,?_⟩
  · intro i
    exact (congrArg (fun a => Vector.get a i) hv.val.1).trans (h.val i)
  · intro i
    rw [show (index d).val.roots.owners = _ from hr.val.1]
    exact g.val i
  · have a := Nat.add_le_add (Nat.add_le_add_right h.work 4) hv.work
    have b := Nat.add_le_add (Nat.add_le_add_right g.work 4) hr.work
    exact Nat.add_le_add (Nat.add_le_add_right a 4) (Nat.add_le_add_right (Nat.add_le_add_right b 4) 6)
  · exact max_le (max_le h.peak hv.peak) (max_le (max_le g.peak hr.peak) le_rfl)

theorem Indexed.groups {y : Index m} (u : Saved m p) (h : Indexed u.data y) :
    u.Grouped y.owners := ⟨h.valid,h.owner⟩

theorem Indexed.list {y : Index m} (u : Saved m p) (h : Indexed u.data y) :
    u.Roots y.roots := by
  refine ⟨h.validRoots,fun v => ?_⟩
  rw [h.roots,Saved.root,Saved.part,decide_eq_true_iff]
  rfl

end Step
end Rank2.UniformForest
