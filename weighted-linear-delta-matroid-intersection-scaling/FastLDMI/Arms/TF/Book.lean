import FastLDMI.Arms.TF.Count

/-! # Abstract specification of the ordered responses

The vector of scalar results is the mathematical denotation of a
linear circuit. It need not be stored in expanded form.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

structure Book (V K : Type) (n : ℕ) where
  arm : Fin n → V → K
  pick : Fin n → Finset V

variable {n : ℕ} {F : Book V K n} {k : Fin n}

namespace Book

def silent (F : Book V K n) (r : V → K) := ∀ i, r ⬝ᵥ F.arm i = 0

def before (F : Book V K n) (r : V → K) (i : Fin n) := ∀ j < i, r ⬝ᵥ F.arm j = 0

def starts (F : Book V K n) (r : V → K) (i : Fin n) :=
  F.before r i ∧ r ⬝ᵥ F.arm i ≠ 0

structure Rule (h : V → V) (B : Matrix V V K) (A : Site V K) (F : Book V K n) : Prop where
  clean : Clean h B A.zone
  active : A.Active h B
  count : n < A.zone.card
  miss : ∀ r, F.silent r → ¬hit h B A.zone A.normal r
  first : ∀ r i, F.starts r i → Maximal h B A r (F.pick i)

section
omit [DecidableEq V]

theorem exists_first (m : ¬ F.silent r) : ∃ k, F.starts r k := by
  classical
  let L := univ.filter (fun i => r ⬝ᵥ F.arm i ≠ 0)
  have h : L.Nonempty := by
    unfold silent at m
    push Not at m
    obtain ⟨i,u⟩ := m
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,u⟩⟩
  obtain ⟨i,o,b⟩ := exists_min_image L id h
  exact ⟨i,fun j y => by_contra (fun z =>
    y.not_ge (b j (mem_filter.mpr ⟨mem_univ _,z⟩))),(mem_filter.mp o).2⟩

theorem starts_add (m : F.starts x k) (a : F.before y k)
    (b : y ⬝ᵥ F.arm k = 0) (c : K) : F.starts (x + c • y) k := by
  refine ⟨fun i n => ?_,?_⟩
  · rw [add_dotProduct,smul_dotProduct,a i n,m.1 i n,smul_zero,add_zero]
  rw [add_dotProduct,smul_dotProduct,b,smul_zero,add_zero];exact m.2

end

theorem Rule.iff (p : F.Rule h B A) (r : V → K) : F.silent r ↔ A.off r := by
  refine ⟨fun z => by_contra (fun m => p.miss _ z (p.active.power _ m)),?_⟩
  intro u
  by_contra z
  obtain ⟨i,n⟩ := exists_first z
  obtain ⟨m,k⟩ := (p.first _ _ n).1
  exact (p.active.iff p.clean Subset.rfl r).mp ⟨_,m.sub,m.whole,k⟩ u

theorem Rule.inside (p : F.Rule h B A) (i : Fin n) : A.inside (F.arm i) := by
  refine ⟨fun j m => ?_,(p.iff A.normal).mpr (fun j n => by rw [p.active.one,one_mul]) i⟩
  rw [← Star.unit_dot j (F.arm i)]
  apply (p.iff _).mpr _ i
  have d : A.pivot ≠ j := fun e => m (e ▸ p.active.mem)
  intro k n
  have g : k ≠ j := fun e => m (e ▸ n)
  simp [d,g]

def pad (s : Finset V) (x : s → K) (i : V) := if m : i ∈ s then x ⟨i,m⟩ else 0

def testMap (F : Book V K n) (s : Finset V) : (s → K) →ₗ[K] (Fin n → K) where
  toFun x i := pad s x ⬝ᵥ F.arm i
  map_add' x y := by
    have h : pad s (x+y) = pad s x + pad s y := by
      ext i;by_cases n : i ∈ s <;> simp [pad,n]
    ext i;simp [h,add_dotProduct]
  map_smul' c x := by
    have h : pad s (c • x) = c • pad s x := by
      ext i;by_cases n : i ∈ s <;> simp [pad,n]
    ext i;simp [h,smul_dotProduct]

theorem Rule.injective (p : F.Rule h B A) :
    Function.Injective (F.testMap (A.zone.erase A.pivot)) := by
  rw [← LinearMap.ker_eq_bot]
  refine eq_bot_iff.mpr (fun x y => ?_)
  have k : F.silent (pad (A.zone.erase A.pivot) x) := fun i =>
    congrFun (LinearMap.mem_ker.mp y) i
  have z := (p.iff _).mp k
  change x = 0
  ext i
  have e := z i (mem_of_mem_erase i.property)
  simpa [pad,i.property] using e

end Book
end FastLDMI.Arms.TF
