import Rank2.UniformForest.Subtree
import Rank2.UniformForest.BalancedSlice
import Rank2.UniformForest.Pool

/-! A Boolean occupancy table and its increasing register. The lookup
function returns a physical label in B, with proof-only index in I. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Online UniformDense

variable {I R : Type} {m : ℕ} {view : R → I} {σ : I ↪ Fin m} {key : I → ℕ}

structure Catalog (view : R → I) (σ : I ↪ Fin m) where
  flag : Fin m → Bool
  valid : Jobs.Occupies σ flag
  name : R → Fin m
  code : ∀ r, name r = σ (view r)
  atKey : ∀ i, flag i = true → R
  lift : ∀ i hi, name (atKey i hi) = i

namespace Catalog
variable (z : Catalog view σ)

def mark (b : Bool) := if b then some (0 : Fin 1) else none

def charge (m : ℕ) := fillW m 32 + Slots.buildW m 1 + 16

@[macro_inline] def build (z : Catalog view σ) : Run (Road m) :=
  let u := fill fun i => Run.step (mark (z.flag i)) 32
  let v := Slots.build u.val
  ⟨⟨1,v.val,0,(Slots.build_ok u.val).val.2⟩,
    u.work+v.work+16,max u.peak v.peak⟩

theorem built (z : Catalog view σ) :
    Post z.build (charge m) 0 (fun r => r.Fits z.flag) := by
  let f := fun i => Run.step (mark (z.flag i)) 32
  have hu := fill_ok (n:=m) (f:=f) (w:=32) (b:=0) (P:=fun i x => x=mark (z.flag i))
    fun _ => ⟨rfl,le_rfl,le_rfl⟩
  have hv := Slots.build_ok (fill f).val
  refine ⟨?_,?_,max_le hu.peak hv.peak⟩
  · intro i
    change (Slots.build (fill f).val).val.owners.get i = some (0 : Fin 1) ↔ _
    rw [hv.val.1,hu.val]
    cases h : z.flag i <;> simp [mark]
  · exact Nat.add_le_add_right (Nat.add_le_add hu.work hv.work) _

structure Row (z : Catalog view σ) where
  road : Road m
  uses : road.Fits z.flag

@[macro_inline] def row (z : Catalog view σ) : Run z.Row :=
  let x := z.build
  ⟨⟨x.val,z.built.val⟩,x.work,x.peak⟩

namespace Row
variable {z : Catalog view σ} (u : z.Row)

@[macro_inline] def get (i : Fin u.road.size) : R :=
  z.atKey (u.road.point i)
    ((u.uses _).mp (u.road.valid.belongs _ i).1)

theorem gets (i : Fin u.road.size) :
    z.name (u.get i) = u.road.point i :=
  z.lift _ _

noncomputable def stream (u : z.Row) : Queue.Stream I :=
  ⟨_,fun i => view (u.get i)⟩

theorem sorted (hk : ∀ i, key i = (σ i).val) :
    u.stream.Sorted key := by
  have hs : key ∘ u.stream.get = fun i => (u.road.point i).val := by
    funext i
    rw [Function.comp_apply,hk]
    exact congrArg Fin.val ((z.code (u.get i)).symm.trans (u.gets i))
  constructor
  · rw [hs]
    exact u.road.valid.increasing u.road.bucket
  intro i
  obtain ⟨j,hj⟩ := (Interior.covers u.uses (σ i)).mp
    ((z.valid _).mpr ⟨i,rfl⟩)
  refine ⟨j,σ.injective ?_⟩
  exact ((z.code _).symm.trans (u.gets j)).trans hj

theorem size [Fintype I] : u.road.size = Fintype.card I :=
  (u.sorted (key:=fun i => (σ i).val) (fun _ => rfl)).card

@[macro_inline] def layout [Fintype I] (u : z.Row)
    (hk : ∀ i, key i = (σ i).val) : Balanced.Layout view (serial key) where
  stream := ⟨_,u.get⟩
  slot r := (u.road.number (z.name r)).getD 0
  exact i := by
    change (u.road.number (z.name (u.get i))).getD 0 = i.val
    rw [u.gets]
    have he : u.road.number (u.road.point i) = some i.val :=
      (u.road.valid.belongs u.road.bucket i).2
    rw [he]
    rfl
  respect i j he := by rw [z.code,z.code,he]
  listed := by
    rw [Queue.Stream.items,List.map_ofFn]
    exact (u.sorted hk).serial_eq

end Row
end Catalog
end Rank2.UniformForest
