import Rank2.Forest.Contraction
import Rank2.Forest.Promotion
import Rank2.Forest.Forecast

/-! A small presentation of the forest labels created by an operation.
The only node types reached are the empty type and a subset of the
vertices. A proposition-valued predicate identifies the exact original
label, including its dependent proof fields. This predicate is erased. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest
variable {m p : ℕ} {Y : Memory m p}

def Nodes (m : ℕ) : Option (Fin m → Prop) → Type
  | none => Empty
  | some f => Subtype f

structure Figure (m p : ℕ) where
  kind : Option (Fin m → Prop)
  finite : Fintype (Nodes m kind)
  forest : Atlas m (Nodes m kind)
  cover : Charge.Covers forest
  frozen : Support m
  stamp : (i : Nodes m kind) → Stamp forest.active (forest.set i) (Fin p)
  free : ∀ i, forest.selected i = true ↔ stamp i = .free
  inside : Inside frozen forest.active
  held : ∀ i j, forest.set i j = true → frozen j = true → ∃ s, stamp i = .inner s

def Figure.model (d : Figure m p) : Memory m p :=
  ⟨Nodes m d.kind,d.finite,d.forest,d.cover,d.frozen,d.stamp,d.free,d.inside,d.held⟩

def Plain (Y : Memory m p) := ∃ t : Figure m p, t.model = Y

theorem plain_empty (m p : ℕ) : Plain (Memory.empty m p) := by
  let y := Memory.empty m p
  exact ⟨⟨none,y.finite,y.forest,y.cover,y.frozen,y.stamp,y.free,y.inside,y.held⟩,rfl⟩

theorem plain_contract {J : Journal Y} {P : Draft J} (z : P.Report) (a : Fin m → Fin 2) :
    Plain (Draft.contract z a) := by
  let y := Draft.contract z a
  let f := fun i : Fin m => P.plan.active i = true ∧ Graph.first P.plan.link i
  exact ⟨⟨some f,y.finite,y.forest,y.cover,y.frozen,y.stamp,y.free,y.inside,y.held⟩,rfl⟩

theorem Plain.promote (h : Plain Y) (c : Y.Change) (hc : Memory.Preserves c) :
    Plain (Memory.promote c hc) := by
  obtain ⟨t,rfl⟩ := h
  let y := Memory.promote c hc
  exact ⟨⟨t.kind,y.finite,y.forest,y.cover,y.frozen,y.stamp,y.free,y.inside,y.held⟩,rfl⟩

structure Label (m p : ℕ) where
  names : Figure m p → Prop
  witness : ∃ f, names f
  identifies : ∀ a b, names a → names b → a.model = b.model

noncomputable def Label.model (z : Label m p) := z.witness.choose.model

theorem Label.plain (z : Label m p) : Plain z.model := ⟨_,rfl⟩

@[macro_inline] def Label.ofPlain (Y : Memory m p) (h : Plain Y) : Label m p where
  names f := f.model = Y
  witness := h
  identifies _ _ a b := a.trans b.symm

@[simp] theorem Label.model_ofPlain (Y : Memory m p) (h : Plain Y) :
    (Label.ofPlain Y h).model = Y := h.choose_spec

end Rank2.UniformForest
