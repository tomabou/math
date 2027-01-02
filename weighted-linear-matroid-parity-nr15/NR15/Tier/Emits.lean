import NR15.Tier.Coverage

/-! A candidate denotes an actual realization, including the list
of original pairs that gave it. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags
open Finset Submodule
variable {F I L H C : Type} [Field F] [DecidableEq L]
  {Q : H → Tagged F I L} {T S : Set H} {J : Finset L} {k : H}
  {o : C → H} {v : C → Channel F I} {r : C → ℤ}
  {label : C → Finset L} {l : List C}

structure Emits (Q : H → Tagged F I L) (T : Set H) (o : C → H)
    (v : C → Channel F I) (r : C → ℤ) (label : C → Finset L) : Prop where
  belong : ∀ i, o i ∈ T
  value : ∀ i, r i = (label i).card
  dis : ∀ i j, o i ≠ o j → Disjoint (label i) (label j)
  cert : ∀ i, ∃ t : F, t ≠ 0 ∧ Value Q (o i) (label i) (t • v i)

def pack (label : C → Finset L) : List C → Finset L
  | [] => ∅
  | i::t => label i ∪ pack label t

theorem mem_pack (label : C → Finset L) (l : List C) (j : L) :
    j ∈ pack label l ↔ ∃ i ∈ l, j ∈ label i := by
  induction l with
  | nil => simp [pack]
  | cons i t ih => simp [pack,ih]

theorem pack_eq [DecidableEq C] (label : C → Finset L) (l : List C) :
    pack label l = l.toFinset.biUnion label := by
  ext i
  simp [mem_pack]

namespace Emits
variable (m : Emits Q T o v r label)
include m

theorem price (h : (l.map o).Nodup) :
    (l.map r).sum = ((pack label l).card:ℤ) := by
  induction l with
  | nil => simp [pack]
  | cons i t ih =>
    rw [List.map_cons,List.nodup_cons] at h
    have d : Disjoint (label i) (pack label t) := by
      apply Finset.disjoint_left.mpr
      intro j e q
      obtain ⟨k,u,a⟩ := (mem_pack _ _ _).mp q
      have ne : o i ≠ o k := fun g => h.1 (List.mem_map.mpr ⟨k,u,g.symm⟩)
      exact Finset.disjoint_left.mp (m.dis _ _ ne) e a
    rw [List.map_cons,List.sum_cons,m.value,ih h.2,pack,card_union_of_disjoint d,Nat.cast_add]

theorem join (h : (l.map o).Nodup) (s : ∀ i ∈ l, o i ∈ S) :
    ∃ c : F, c ≠ 0 ∧ ∃ w b x, Use Q S (pack label l) w b x (c • (l.map v).prod) := by
  induction l generalizing S with
  | nil => exact ⟨1,one_ne_zero,0,0,1,by rw [one_smul];exact .empty _⟩
  | cons i t ih =>
    rw [List.map_cons,List.nodup_cons] at h
    have low : ∀ j ∈ t, o j ∈ S \ {o i} := fun j e =>
      ⟨s j (List.mem_cons_of_mem _ e),fun u => h.1 (List.mem_map.mpr ⟨j,e,u⟩)⟩
    obtain ⟨u,p,a,b,x,q⟩ := m.cert i
    obtain ⟨z,l,r,d,y,t'⟩ := ih h.2 low
    exact ⟨u*z,mul_ne_zero p l,a+r,b+d,x*y,by
      rw [List.map_cons,List.prod_cons,pack,mul_smul,← mul_smul_comm,← smul_mul_assoc]
      exact Use.take (s i List.mem_cons_self) q t'⟩

theorem realize (h : (l.map o).Nodup) :
    ∃ c : F, c ≠ 0 ∧ ∃ w b x, Use Q T (pack label l) w b x (c • (l.map v).prod) :=
  m.join h (fun i _ => m.belong i)

end Emits
end NR15.Tier.Tree
