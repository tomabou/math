import Rank2.UniformForest.Label

/-! Indexable forest headers. The empty record is a single tag.
A populated record has one constant-size row per vertex. Columns for
selected and pivot are read at the root supplied by owner. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest
variable {m p : ℕ} {Y : Memory m p}

structure Header (m : ℕ) where
  owner : Option (Fin m)
  parent : Fin m
  frozen : Bool
  selected : Bool
  pivot : Line m

def Header.blank (v : Fin m) : Header m := ⟨none,v,false,false,(v,0)⟩

structure Sheet (m : ℕ) where
  rows : Option (Vector (Header m) m)

def Sheet.read (z : Sheet m) (v : Fin m) : Header m :=
  match z.rows with
  | none => .blank v
  | some rows => rows.get v

noncomputable def atRoot (Y : Memory m p) (i : Y.nodes) := (Y.forest.tree i).root

theorem distinct_roots (Y : Memory m p) : Function.Injective (atRoot Y) := by
  intro i j h
  have hi : Y.forest.set i (atRoot Y i) = true := (Y.forest.tree i).mem
  rw [h] at hi
  exact Y.cover.unique hi (Y.forest.tree j).mem

structure Describes (z : Sheet m) (Y : Memory m p) : Prop where
  live : ∀ v, (z.read v).owner.isSome = Y.forest.active v
  name : ∀ i v, Y.forest.set i v = true → (z.read v).owner = some (atRoot Y i)
  parent : ∀ v, (z.read v).parent = Y.cover.parent v
  frozen : ∀ v, (z.read v).frozen = Y.frozen v
  selected : ∀ i, (z.read (atRoot Y i)).selected = Y.forest.selected i
  pivot : ∀ i, (z.read (atRoot Y i)).pivot = Y.forest.outPivot i

structure Saved (m p : ℕ) where
  data : Sheet m
  label : Label m p
  ok : Describes data label.model

namespace Saved

noncomputable def model (u : Saved m p) := u.label.model

@[macro_inline] def ofRaw (data : Sheet m) (Y : Memory m p) (hp : Plain Y)
    (hx : Describes data Y) : Saved m p :=
  ⟨data,Label.ofPlain Y hp,by rw [Label.model_ofPlain];exact hx⟩

@[simp] theorem model_ofRaw (data : Sheet m) (Y : Memory m p) (hp : Plain Y)
    (hx : Describes data Y) : (ofRaw data Y hp hx).model = Y := Label.model_ofPlain _ _

theorem empty_sheet (m p : ℕ) : Describes ⟨none⟩ (Memory.empty m p) := by
  refine ⟨fun _ => rfl,fun i => (nomatch i),fun v => ?_,fun _ => rfl,
    fun i => (nomatch i),fun i => (nomatch i)⟩
  rw [Charge.Covers.parent,dite_eq_right (by simp [Memory.empty])]
  rfl

def empty (m p : ℕ) : Saved m p :=
  ofRaw ⟨none⟩ (Memory.empty m p) (plain_empty m p) (empty_sheet m p)

@[simp] theorem model_empty (m p : ℕ) : (empty m p).model = Memory.empty m p :=
  model_ofRaw ..

variable (u : Saved m p)

def owner (v : Fin m) := (u.data.read v).owner
def parent (v : Fin m) := (u.data.read v).parent
def active (v : Fin m) := (u.owner v).isSome
def frozen (v : Fin m) := (u.data.read v).frozen
def selected (v : Fin m) := (u.data.read v).selected
def part (r v : Fin m) := decide (u.owner v = some r)
def root (v : Fin m) := u.part v v
def projector (v : Fin m) : Option (Line m) :=
  match u.owner v with
  | none => none
  | some r =>
    let t := u.data.read r
    if t.selected then some t.pivot else none

theorem distinct : Function.Injective (fun i => (u.model.forest.tree i).root) :=
  distinct_roots u.model

theorem parent_eq (i : Fin m) : u.parent i = u.model.cover.parent i := u.ok.parent i
theorem active_eq (i : Fin m) : u.active i = u.model.forest.active i := u.ok.live i
theorem frozen_eq (i : Fin m) : u.frozen i = u.model.frozen i := u.ok.frozen i

theorem owner_eq (i : u.model.nodes) (v : Fin m) (hv : u.model.forest.set i v = true) :
    u.owner v = some (u.model.forest.tree i).root := u.ok.name i v hv

theorem owner_active (v : Fin m) (ha : u.model.forest.active v = true) :
    u.owner v = some (u.model.forest.tree (u.model.cover.owner v ha)).root :=
  u.owner_eq _ v (u.model.cover.owner_mem v ha)

theorem owner_exists {v r : Fin m} (hv : u.owner v = some r) :
    ∃ i : u.model.nodes, u.model.forest.set i v = true ∧ (u.model.forest.tree i).root = r := by
  have ha : u.model.forest.active v = true := by rw [← u.active_eq,active,hv];rfl
  exact ⟨_,u.model.cover.owner_mem v ha,Option.some.inj ((u.owner_active v ha).symm.trans hv)⟩

theorem root_iff (v : Fin m) : u.root v = true ↔
    ∃ i : u.model.nodes, (u.model.forest.tree i).root = v := by
  rw [root,part,decide_eq_true_iff]
  constructor
  · intro hv
    obtain ⟨i,_,hi⟩ := u.owner_exists hv
    exact ⟨i,hi⟩
  rintro ⟨i,rfl⟩
  exact u.owner_eq _ _ (u.model.forest.tree i).mem

theorem selected_eq (i : u.model.nodes) :
    u.selected (u.model.forest.tree i).root = u.model.forest.selected i := u.ok.selected i

theorem part_eq (i : u.model.nodes) (v : Fin m) :
    u.part (u.model.forest.tree i).root v = u.model.forest.set i v := by
  apply Bool.eq_iff_iff.mpr
  rw [part,decide_eq_true_iff]
  refine ⟨fun hv => ?_,u.owner_eq i v⟩
  obtain ⟨j,hj,he⟩ := u.owner_exists hv
  obtain rfl := u.distinct he
  exact hj

theorem projector_eq (i : Fin m) (ha : u.model.forest.active i = true) :
    u.projector i = if u.model.forest.selected (u.model.cover.owner i ha)
      then some (u.model.forest.outPivot (u.model.cover.owner i ha)) else none := by
  rw [projector,u.owner_active i ha]
  let j := u.model.cover.owner i ha
  change (if u.selected (u.model.forest.tree j).root then some (u.data.read (atRoot u.model j)).pivot
    else none) = _
  rw [u.selected_eq]
  have h : (u.data.read (atRoot u.model j)).pivot = u.model.forest.outPivot j := u.ok.pivot j
  rw [h]

end Saved
end Rank2.UniformForest
