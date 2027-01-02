import NR15.Root.CarrierWire

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}
variable {S U Q : Finset I} {e : I → ℕ} {χ : I → Bool}
    {W : Flag.Sequence I F} {h : I → I} {K : Matrix I I F}
    {α : Bool} {f g : I → F} {ρ : I → ℕ} {Z : ℕ}

variable {W₀ : Flag.Sequence S F} {out : Loom.Package F} {Q₀ : ↥S → ↥S → F}
  {z : Seed F}
variable (p : Prepared K h S e χ z)
local notation "lifted" => List.map liftNote W₀

theorem dark_size {B : Flag.Sequence I F} (c : Wires.Correct e χ (fun _ => 0) a B y)
    (w : LinearIndependent F (NR15.Flag.Ordered.TF.emitted B)) :
    (black y).1 ≤ (dark χ univ).card := by
  let D := (range (len y)).filter fun j => palette y j
  have lt (j : D) : j.val < B.length := by
    rw [← c.size]
    exact mem_range.mp (mem_filter.mp j.property).1
  let b := fun j : D => (⟨j.val,lt j⟩ : Fin B.length)
  have i : Function.Injective b := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  rw [c.indices.2,← Fintype.card_coe]
  apply Loom.shadow_count (w.comp b i)
  intro j k n
  change (B[j.val]'(lt j)).1 k = 0
  by_contra m
  exact n (mem_filter.mpr ⟨mem_univ _,(c.color _ (lt j) k m).trans ((mem_filter.mp j.property).2)⟩)

include p
theorem reply (r : TF.Reply (within S (mask K h)) (owner p.all p.idem) (cut S f) (here S ρ) ∅
    (here S e) (here S χ) (fun _ => 0) a W₀ Q₀ out Z) :
    Sized χ S out.1.1 Z ∧ Feeds e χ S lifted out.1.1 ∧ Reach e h lifted out.1 := by
  have c := r.valid.correct
  refine ⟨⟨?_,?_,?_,?_⟩,⟨by rw [List.length_map,c.size],
    ?_,?_,c.indices,?_,?_⟩,⟨?_⟩⟩
  · rw [c.size,r.valid.length,Fintype.card_coe]
  · rw [← Partition.dark_cast]
    exact dark_size c r.accepted.independent
  · simpa only [Fintype.card_coe] using r.total
  · simpa only [Partition.dark_cast] using r.restricted
  · intro j u; rw [List.getElem_map]; exact extend_on _ _
  · intro j u i v
    rw [List.getElem_map] at v
    have d : i ∈ S := by by_contra t; exact v (extend_on _ _ i t)
    apply c.color _ (by simpa using u) ⟨i,d⟩
    simpa only [liftNote,Schur.extend,dite_eq_left d] using v
  · intro m g h j u _
    rw [List.getElem_map,liftNote,cast_dot]
    exact c.full m (cut S g) (fun i _ => h _ i.property) _ _ (Set.mem_univ _)
  · intro m g h j u b
    rw [List.getElem_map,liftNote,cast_dot]
    exact c.dark m (cut S g) (fun i t => h _ (mem_filter.mpr ⟨i.property,t⟩)) _ _ b
  intro j u
  rw [List.getElem_map]
  have v : j < W₀.length := by simpa using u
  change Stack.Lists _ ((Wires.touched h (castOut W₀[j].2)).image e)
  have t : (Wires.touched h (castOut W₀[j].2)).image e =
      (Wires.touched (owner p.all p.idem) W₀[j].2).image (here S e) := by
    ext i
    simp only [Wires.touched,mem_image,mem_filter]
    constructor
    · rintro ⟨k,⟨u,r⟩,rfl⟩
      obtain ⟨k,w,rfl⟩ := mem_image.mp u
      exact ⟨k,⟨w,fun z => r (congrArg Subtype.val z)⟩,rfl⟩
    rintro ⟨k,⟨u,r⟩,rfl⟩
    exact ⟨k.val,⟨mem_image_of_mem _ u,fun z => r (Subtype.ext z)⟩,rfl⟩
  rw [t]
  exact r.valid.supports.support j v

end NR15.Root.Carrier
