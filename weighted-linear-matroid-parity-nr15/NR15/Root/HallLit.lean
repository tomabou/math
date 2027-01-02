import NR15.Root.HallAwake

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

variable (r₀ : Raw K h ρ S U R V e)
include r₀

theorem Raw.closed (H : Finset ℕ) :
    litAxes V H e ⊆ S ∧ AllOrNone h (litAxes V H e) := by
  constructor
  · intro i m
    obtain ⟨j,v,u⟩ := mem_biUnion.mp m
    exact r₀.bounded _ (lit_iff.mp v).1 u
  intro i m l t
  obtain ⟨j,v,u⟩ := mem_biUnion.mp m
  exact mem_biUnion.mpr ⟨j,v,(r₀.valid _ (lit_iff.mp v).1).closed _ u _ t⟩

theorem Raw.close (H : Finset ℕ) :
    litSlots V H e ⊆ R ∧ R \ V ∪ litSlots V H e ⊆ R ∧
    (R \ V ∪ litSlots V H e) \ litSlots V H e = R \ V := by
  have t : litSlots V H e ⊆ R := fun _ m => r₀.sub (lit_iff.mp m).1
  refine ⟨t,union_subset sdiff_subset t,?_⟩
  ext i
  rw [mem_sdiff,mem_union]
  exact ⟨fun p => p.1.resolve_right p.2,
    fun p => ⟨.inl p,fun q => (mem_sdiff.mp p).2 (lit_iff.mp q).1⟩⟩

theorem Raw.file (g : Light R V (logical K e (incoming e)) H)
    (dag : Triangle H (V ∩ H) (logical K e (incoming e))) :
    File K h ρ (litAxes V H e) U (R \ V ∪ litSlots V H e) (litSlots V H e) e := by
  obtain ⟨s,c⟩ := r₀.closed H
  obtain ⟨_,r,u⟩ := r₀.close H
  refine ⟨r₀.yard.sub s c,r₀.apart.mono_left s,subset_union_right,r₀.rank,?_,
    ?_,?_,fun _ p => r₀.valid _ (lit_iff.mp p).1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i m n j q
    have y := mem_sdiff.mp (u.subset (mem_sdiff.mpr ⟨m,n⟩))
    exact r₀.order _ y.1 y.2 _ (lit_iff.mp q).1
  · rw [u]; exact r₀.source
  · rw [u]; exact r₀.units
  · exact fun _ m _ p => mem_biUnion.mpr ⟨_,m,p⟩
  · exact fun _ m => mem_biUnion.mp m
  · intro i m j n l
    rcases r₀.split _ (r m) _ (r n) l with z|⟨v,w,z⟩
    · exact .inl z
    exact .inr ⟨(mem_union.mp m).resolve_left (fun h => (mem_sdiff.mp h).2 v),
      (mem_union.mp n).resolve_left (fun h => (mem_sdiff.mp h).2 w),z⟩
  · exact fun _ m _ n l d _ y =>
      r₀.from_lit g dag (lit_iff.mp m).1 (lit_iff.mp n).1 (lit_iff.mp n).2 l d y

  · intro i m T l f L u N b _ t
    obtain ⟨j,v,y,A,B,d⟩ := r₀.first _ (lit_iff.mp m).1 _ _ _ _ _ _ b _ t
    exact ⟨j,keep_lit m v (by rw [d,b]; rfl),y,A,B,d⟩
  · intro i m T l f L u N b
    obtain ⟨j,v,A,p,d⟩ := r₀.base _ (lit_iff.mp m).1 _ _ _ _ _ _ b
    exact ⟨j,keep_lit m v (by rw [d,b]; rfl),A,p,d⟩
  intro i m T l k d j p n
  obtain ⟨j,v,b,t,y⟩ := r₀.second _ (lit_iff.mp m).1 _ _ _ d _ p n
  exact ⟨j,keep_lit m v (by rw [b,d]; rfl),b,t,y⟩

end NR15.Root.Hall
