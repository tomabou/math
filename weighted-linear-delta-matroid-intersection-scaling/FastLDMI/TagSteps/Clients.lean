import FastLDMI.TagSteps.Contact
import FastLDMI.DTree.Dynamic
import FastLDMI.TagSteps.Address
import FastLDMI.DTree.Blocks
import FastLDMI.DTree.Detect
import FastLDMI.DTree.Fruit
import FastLDMI.DTree.Ports
import FastLDMI.TagSteps.Entry
import FastLDMI.DTree.Sample
import FastLDMI.DTree.Packet

/-! Refinement is preserved by the actual recursive fill and sum loops, including every charge on each loop iteration. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open scoped Matrix
noncomputable section

variable {W V I T K : Type}

open Blocking

theorem Refines.after {A B : Type} {x y : MM.Result A}
    (h : Refines x y) (f : A → B) (k : ℕ) :
    Refines (MM.Result.mk (f x.value) (x.cost+k)) (MM.Result.mk (f y.value) (y.cost+k)) :=
  ⟨congrArg f h.1,Nat.add_le_add_right h.2 k⟩

theorem fill_loop [DecidableEq V] {A : Type} {x y : V → MM.Result A}
    (h : ∀ i, Refines (x i) (y i)) (init : A) (l : List V) :
    Refines (Emit.fillLoop x init l) (Emit.fillLoop y init l) := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    simp only [Refines,Emit.fillLoop,(h i).1,ih.1,true_and]
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (h i).2 _) _) ih.2) _

theorem fill_refines [DecidableEq V] {A : Type} {x y : V → MM.Result A}
    (h : ∀ i, Refines (x i) (y i)) (init : A) (v : Index V) :
    Refines (v.fill init x) (v.fill init y) :=
  let k := fill_loop h init v.list
  ⟨k.1,Nat.add_le_add_left k.2 _⟩

theorem table_refines [Field K] [DecidableEq V] {x y : V → V → MM.Result K}
    (h : ∀ i j, Refines (x i j) (y i j)) (v : Index V) :
    Refines (v.table x) (v.table y) := by
  apply fill_refines
  intro i
  have k := fill_refines (h i) 0 v
  exact ⟨k.1,Nat.add_le_add_left k.2 _⟩

theorem accum_loop [Field K] {x y : V → MM.Result K}
    (h : ∀ i, Refines (x i) (y i)) (l : List V) :
    Refines (Index.accum x l) (Index.accum y l) := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    simp only [Refines,Index.accum,(h i).1,ih.1,true_and]
    exact Nat.add_le_add_right (Nat.add_le_add (h i).2 ih.2) _

theorem total_refines [Field K] {x y : V → MM.Result K}
    (h : ∀ i, Refines (x i) (y i)) (v : Index V) :
    Refines (v.total x) (v.total y) :=
  (accum_loop h v.list).after id _

end
end FastLDMI.TagSteps

/-! Insert the guarded reader at the actual tight-root, root-port and ray scans. All surrounding overheads are those of the existing callers. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]

theorem at_store (u : Store V K) (r : V → GuardRows.Line V K)
    (h : GuardRows.view r = u.B) (i j : Option V) :
    Refines (raw u.q r i j).result (Tag.gated id u.q u.B i j) := by
  refine (raw_refines id u.q r (position_root i) (position_root j)).trans ?_
  rw [← h]
  exact gated_bound ..

theorem cache_refines [DecidableEq V] (v : Index V) (u : Store V K)
    (r : V → GuardRows.Line V K) (h : GuardRows.view r = u.B) :
    Refines (let c := v.table fun i j => (raw u.q r (some i) (some j)).result
             MM.Result.mk (Matrix.of c.value) (c.cost+7))
      (Root.cache v u) :=
  (table_refines (fun i j => at_store u r h (some i) (some j)) v).after Matrix.of 7

theorem access_refines (u : Store (Axes T I) K)
    (r : Axes T I → GuardRows.Line (Axes T I) K) (h : GuardRows.view r = u.B)
    (i j : Axes T (Axes T I)) :
    Refines (let x := Port.route Sum.inl u.m i
             let y := Port.route Sum.inl u.m j
             let c := (raw u.q r (some x) (some y)).result
             MM.Result.mk c.value (c.cost+22)) (Root.access u i j) :=
  (at_store u r h (some (Port.route Sum.inl u.m i)) (some (Port.route Sum.inl u.m j))).after id 22

theorem ray_refines [DecidableEq W] (v : Index W) (e : W → V)
    (x : Tier.Traverse.State V K) (r : V → GuardRows.Line V K) (h i : W) :
    Refines (v.fill 0 fun j =>
      let c := (gated e x.q r (some j) (some i)).result
      MM.Result.mk ((if i = j then 1 else 0) + (if i = h then 0 else c.value)) (c.cost+19))
      (DTree.emitRay v e x (GuardRows.view r) h i) := by
  apply fill_refines
  intro j
  exact (gated_bound e x.q r (some j) (some i)).after
    (fun z => (if i = j then 1 else 0) + (if i = h then 0 else z)) 19

end
end FastLDMI.TagSteps

/-! The port reader in the rapid procedure uses the same contact on the two optional vertices. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]
variable {g : W → I}

def portValue (E : Matrix T T K) (F : Matrix T W K) (x y : T ⊕ W) (c : K) :=
  match x,y with
  | .inl t,.inl u => E t u
  | .inl t,.inr v => F t v
  | .inr v,.inl t => -(F t v)
  | .inr _,.inr _ => -c

theorem ports_refines (s : Tier.Traverse.Entry V K) (e : W → V)
    (r : V → GuardRows.Line V K) (h : GuardRows.view r = s.item.low.B)
    (a : Heads g) (E : Matrix T T K) (F : Matrix T W K) (i j : Axes T W) :
    Refines (let x := Match.index a i
             let y := Match.index a j
             let c := (gated e s.item.low.q r (Match.vertex x) (Match.vertex y)).result
             MM.Result.mk (portValue E F x y c.value) (c.cost+42))
      (Match.read a E F (DTree.crossed s e) i j) := by
  simp only [Match.read]
  generalize Match.index a i = x
  generalize Match.index a j = y
  have k := (crossed_bound s e r h (Match.vertex x) (Match.vertex y)).after
    (portValue E F x y) 42
  cases x <;> cases y <;> exact k

end
end FastLDMI.TagSteps

/-! All three calls to Tag.entry in the online table and sample loops. Only the inner reader changes. -/

namespace FastLDMI.TagSteps
open LDMI DTree Arbor Steps
open Polar Bundle
open scoped Matrix
noncomputable section

variable {W V I T K : Type}
variable [Field K]
variable [DecidableEq W] [DecidableEq I] {g : W → I}

theorem blend_refines (s : Tier.Traverse.Entry V K) (e : W → V)
    (r : V → GuardRows.Line V K) (h : GuardRows.view r = s.item.low.B)
    (a : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (j : I) (u : Index (Part g j)) (v : Part g j → K) (x : Tag g T) :
    Refines (u.total fun i =>
      let c := (pricedEntry a E F e s.item.low.q r x (.atom j i)).result
      MM.Result.mk (v i * c.value) (c.cost+15))
      (Online.blend a E F (DTree.crossed s e) j u v x) := by
  apply total_refines
  intro i
  exact (priced_entry a E F s e r h x (.atom j i)).after (fun z => v i * z) 15

theorem sample_refines (s : Tier.Traverse.Entry V K) (e : W → V)
    (r : V → GuardRows.Line V K) (h : GuardRows.view r = s.item.low.B)
    (w : Index (Axes T I)) (a z : Heads g) (E : Matrix T T K) (F : Matrix T W K)
    (j : I) (y : Axes T I → K) (i : Part g j) :
    Refines (w.total fun k =>
      let c := (pricedEntry a E F e s.item.low.q r (.atom j i) (Tag.point z k)).result
      MM.Result.mk (c.value * y k) (c.cost+22))
      (Online.testRow w a z E F (DTree.crossed s e) j y i) := by
  apply total_refines
  intro k
  exact (priced_entry a E F s e r h (.atom j i) (Tag.point z k)).after (fun z => z * y k) 22

theorem packed_refines {R : Type} [DecidableEq T] [DecidableEq R]
    (s : Tier.Traverse.Entry V K) (e : W → V)
    (r : V → GuardRows.Line V K) (h : GuardRows.view r = s.item.low.B)
    (p : Online.Layout g T R) (a z : Heads g) (ψ : R → W)
    (E : Matrix T T K) (F : Matrix T W K) :
    Refines (p.slots.table fun i k =>
      let c := (pricedEntry a E F e s.item.low.q r
        (Online.mark z ψ i) (Online.mark z ψ k)).result
      MM.Result.mk c.value (c.cost+28))
      (Online.packed p a z ψ E F (DTree.crossed s e)) := by
  apply table_refines
  intro i k
  exact (priced_entry a E F s e r h (Online.mark z ψ i) (Online.mark z ψ k)).after id 28

end
end FastLDMI.TagSteps
