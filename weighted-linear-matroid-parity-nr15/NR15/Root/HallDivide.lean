import NR15.Root.HallLiving

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}

variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.second_covers (p : i ∈ V) (q : (e i).tier ≠ true)
    (z : r ∈ reserve k₀ T e i) : r ∈ living k₀ T e P V := by
  obtain ⟨l,u,v,n,d⟩ := mem_carry.mp z
  have a := w.valid _ p
  obtain ⟨X,j,m,x⟩ := Valid_second a q
  rw [x,area] at v
  rw [x] at a
  have t := (w.route.out _ u n).2
  rw [(a.1.2 _).mp v] at t
  obtain ⟨k,w₀,b,_⟩ := w.second _ p _ _ _ x _ v t
  refine mem_biUnion.mpr ⟨k,mem_retained.mpr ⟨w₀,.inr
    ⟨by rw [b]; exact Bool.false_ne_true,by rw [out,b]; exact u⟩⟩,?_⟩
  rw [reserve,b]
  exact mem_carry.mpr ⟨l,u,v,n,d⟩

theorem Passage.divide :
    living k₀ T e P V ∪ pending (change P V e) (reserve k₀ T e) = T := by
  refine Subset.antisymm (union_subset w.territory ?_) ?_
  · intro l m
    obtain ⟨j,q,p⟩ := mem_biUnion.mp m
    exact w.stock (mem_inter.mp (mem_change.mp q).1).2 p
  intro l m
  rw [← w.route.carry_all] at m
  obtain ⟨r,y,z,n,d⟩ := mem_carry.mp m
  obtain ⟨i,p,a⟩ := w.covered _ z
  have b : l ∈ reserve k₀ T e i := mem_carry.mpr ⟨_,y,a,n,d⟩
  by_cases v : Free e P i
  · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_retained.mpr ⟨p,.inl v⟩,b⟩)
  obtain ⟨j,q,u⟩ := w.spawn p v
  rw [reserve,u] at b
  by_cases x : (e j).tier = true
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_change.mpr ⟨q,x⟩,b⟩)
  exact mem_union_left _ (w.second_covers (mem_inter.mp q).2 x b)

theorem Passage.far (p : i ∈ retained T e P V) (q : j ∈ change P V e) :
    Disjoint (e i).area (e j).area :=
  (w.equalArea (w.sub (mem_retained.mp p).1)
    (w.sub (mem_inter.mp (mem_change.mp q).1).2)).resolve_right fun u =>
      w.retain_safe p _ (mem_change.mp q).1 u (mem_change.mp q).2

theorem Passage.far_reserve (q : j ∈ change P V e) :
    Disjoint (living k₀ T e P V) (reserve k₀ T e j) := by
  refine disjoint_left.mpr ?_
  intro l m
  obtain ⟨i,p,a⟩ := mem_biUnion.mp m
  exact disjoint_left.mp (w.route.carry_apart (w.valid _ (mem_retained.mp p).1).closed
    (w.far p q)) a

end NR15.Root.Hall
