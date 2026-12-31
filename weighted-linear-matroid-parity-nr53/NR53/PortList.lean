import NR53.WedgeRead

/-! P.5 substitution. Each part may occur at most once. A product
can be expanded in both directions if each local family spans the
same space. The empty choice requires no slot. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {A : Matrix I I F}

section
variable {V : Type} [AddCommGroup V] [Module F V]
  {A B : H → Set (Ext F V)} {S : Set H} {x y : Ext F V}

inductive Mix (A : H → Set (Ext F V)) : Set H → Ext F V → Prop
  | empty (S : Set H) : Mix A S 1
  | take {S : Set H} {h : H} {x y : Ext F V} :
      h ∈ S → x ∈ A h → Mix A (S \ {h}) y → Mix A S (x*y)

def blends (F : Type) [Field F] [Module F V] (A : H → Set (Ext F V)) (S : Set H) :=
  Submodule.span F {x | Mix A S x}

theorem Mix.member (m : Mix A S x) : x ∈ blends F A S := Submodule.subset_span m

theorem mul_blends {h : H} (k : h ∈ S) (a : x ∈ Submodule.span F (A h))
    (b : y ∈ blends F A (S \ {h})) : x*y ∈ blends F A S := by
  induction a using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ h g => rw [add_mul]; exact Submodule.add_mem _ h g
  | smul r z _ g => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r g
  | mem x u =>
    unfold blends at b
    induction b using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ h g => rw [mul_add]; exact Submodule.add_mem _ h g
    | smul r z _ g => rw [mul_smul_comm]; exact Submodule.smul_mem _ r g
    | mem y m => exact (Mix.take k u m).member

theorem replace_parts (e : ∀ h ∈ S, A h ⊆ Submodule.span F (B h)) :
    blends F A S ≤ blends F B S := by
  apply Submodule.span_le.mpr
  intro x a
  change Mix A S x at a
  induction a with
  | empty => exact (Mix.empty _).member
  | take q u _ ih =>
    exact mul_blends q (e _ q u) (ih (fun h y => e h y.1))

theorem swap_parts (e : ∀ h ∈ S, Submodule.span F (A h) = Submodule.span F (B h)) :
    blends F A S = blends F B S := by
  apply le_antisymm
  · apply replace_parts
    intro h v
    rw [← e h v]
    exact Submodule.subset_span
  · apply replace_parts
    intro h v
    rw [e h v]
    exact Submodule.subset_span

theorem realizes {L : Ext F V →ₗ[F] F} (m : x ∈ blends F A S) (e : L x ≠ 0) :
    ∃ y, Mix A S y ∧ L y ≠ 0 := by
  by_contra! h
  have u : blends F A S ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (fun {y} b => LinearMap.mem_ker.mpr (h y b))
  exact e (LinearMap.mem_ker.mp (u m))

end

/-! Each edge contributes its tip followed by its hub. The tests
use the two arguments in that order throughout. -/
def doubleList : List U → List (U × Bool)
  | [] => []
  | i::l => (i,false) :: (i,true) :: doubleList l

theorem mem_double (l : List U) (i : U) (b : Bool) :
    (i,b) ∈ doubleList l ↔ i ∈ l := by
  induction l with
  | nil => simp [doubleList]
  | cons j l ih => cases b <;> simp [doubleList,ih]

theorem nodup_double {l : List U} (e : l.Nodup) : (doubleList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons j l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp e
    simp [doubleList,List.nodup_cons,mem_double,a,ih b]

theorem list_lift {T : Finset U} (l : List U) (e : ∀ i ∈ l, i ∈ T) :
    ∃ m : List ↥T, m.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨m,rfl⟩ := ih (fun j u => e j (by simp [u]))
    exact ⟨⟨i,e i (by simp)⟩::m,rfl⟩

def bothEnds (R : Hubs D H) (j : U) : Ext F (I → F) :=
  basisElt F (R.tip j) * basisElt F (R.hub (R.tag j))

def bundle (R : Hubs D H) : List U → Ext F (I → F)
  | [] => 1
  | i::l => bothEnds R i * bundle R l

theorem bundle_word (R : Hubs D H) (T : Finset U) (l : List ↥T) :
    bundle R (l.map Subtype.val) = word F (axis F ∘ R.port T) (doubleList l) := by
  induction l with
  | nil => rfl
  | cons i l h =>
    rw [List.map_cons,bundle,doubleList,word,word,h,bothEnds,mul_assoc]
    rfl

theorem bundle_test (R : Hubs D H) (c z : I → F) {T : Finset U} {l : List U}
    (u : l.Nodup) (e : ∀ i, i ∈ l ↔ i ∈ T) :
    z ⬝ᵥ response (dotProductEquiv F I c) ((matrixForm D.form).C (bundle R l)) ≠ 0 ↔
      (R.inputRow c).success z T := by
  classical
  obtain ⟨m,rfl⟩ := list_lift (T := T) l (fun i => (e i).mp)
  have h : ∀ i : ↥T, i ∈ m := by
    intro i
    obtain ⟨j,v,y⟩ := List.mem_map.mp ((e i).mpr i.2)
    exact Subtype.ext y ▸ v
  rw [bundle_word,read_word _ _ _ _ (nodup_double u.of_map)
    (fun ⟨i,b⟩ => (mem_double m i b).mpr (h _))]
  rfl

end NR53.Wedge
