import Rank2.UniformForest.GuardSeal
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue
open scoped Classical

namespace Protect
variable {D : Support m} {i j : Fin m} {z : Fin m → Fin 2}
    {l : Layout Y} {o : Ref Y}

variable {I U : Type} [Fintype I] [Address I] {β : Type}

theorem increasing {s : Stream I} (h : s.Sorted Address.key) :
    s.items = ordered Finset.univ := by
  have hp : s.items.Pairwise (Address.before (I:=I)) := by
    rw [Stream.items,List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact (h.strict (show (⟨i,_⟩ : Fin s.size) < ⟨j,_⟩ from hij)).le
  apply List.Perm.eq_of_pairwise' hp ((pairwise_ordered _).imp (fun h => h.le))
  refine List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr h.get.injective)
    (nodup_ordered _) |>.mpr ?_
  intro i
  simp only [List.mem_ofFn,mem_ordered,Finset.mem_univ,iff_true]
  exact h.onto _

variable {view : U → I} {σ₀ : I ↪ Fin m} {z₀ : Catalog view σ₀}

@[macro_inline] def visit (d : z₀.Row) (f : U → List β) : List β :=
  (List.ofFn d.get).flatMap f

theorem visited (d : z₀.Row) (h : ∀ i, Address.key i = (σ₀ i).val)
    {f : U → List β} {g : I → List β} (hf : ∀ u, f u = g (view u)) :
    visit d f = (ordered Finset.univ).flatMap g := by
  rw [visit,←increasing (d.sorted h),Stream.items]
  change _ = (List.ofFn (view ∘ d.get)).flatMap g
  rw [←List.map_ofFn,List.flatMap_map]
  exact List.flatMap_congr (fun i _ => hf i)

@[macro_inline] def roots (l : Layout Y) :
    Catalog (Ref.idx (Y:=Y)) (Reader.positions Y) where
  flag := l.occupied
  valid := l.occupied_iff
  name := Ref.root
  code := Ref.ok
  atKey := l.ofRoot
  lift _ _ := rfl

abbrev Live (B : Support m) := { i // B i = true }

def index (B : Support m) : Live B ↪ Fin m := ⟨Subtype.val,Subtype.val_injective⟩

@[macro_inline] def live (d : Sheet m) (h : Describes d Y) :
    Catalog id (index Y.forest.active) where
  flag i := (d.read i).owner.isSome
  valid i := by
    change (d.read i).owner.isSome = true ↔ _
    rw [h.live]
    constructor
    · exact fun e => ⟨⟨i,e⟩,rfl⟩
    rintro ⟨j,rfl⟩
    exact j.property
  name := Subtype.val
  code _ := rfl
  atKey i hi := ⟨i,(h.live i) ▸ hi⟩
  lift _ _ := rfl
end Protect
end Rank2.UniformForest.Interior
