import NR15.Flag.GateOwner
import NR15.Flag.OrderedCombine

/-! Split any physical support by child. Unused children have value
one. The ordered list of child factors can be fixed independently of
the chosen support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

def take (own : H → Set D) (m : H) (B : Finset D) :=
  B.filter (fun u => u ∈ own m)

variable (sound : Sound Q R stem) (acct : Account Q R pay own)

include acct in
theorem sits (q : Use Q S B w b X Y) (sub : S ⊆ R) :
    ∀ l ∈ B, ∃ k ∈ S, l ∈ own k := by
  intro l h
  exact (use_priced (S:=S) (B:=own) (Z:={a | ∃ k ∈ S, a ∈ own k})
    (fun i e => acct.price i (sub e))
    (fun _ e _ f => acct.dis (sub e) (sub f))
    (fun k e _ y => ⟨k,e,y⟩) q).1 h

include sound acct in
theorem extract (q : Use Q S B w b X Y) (sub : S ⊆ R) (u : m ∈ R) :
    ∃ A x w' b' X' Y', Value Q m (take own m B) x ∧
      Use Q (S \ {m}) A w' b' X' Y' ∧ Y = x * Y' ∧
      ∀ i ∈ R, i ≠ m → take own i B = take own i A := by
  by_cases n : markedOn own B m
  · obtain ⟨C,A,s,d,z,x,_,_,_,y,v,mark,h,rfl,e⟩ := head sound acct q sub u n
    have c : Value Q m C x := ⟨s,d,z,v⟩
    have nz : C ≠ ∅ := by
      obtain ⟨k,f,_⟩ := mark
      exact nonempty_iff_ne_empty.mp ⟨k,f⟩
    rw [spoke_eq _ (sound.fixed _ u _ _ c) (sound.safe _ u _ nz _ c)] at e
    have p : take own m (C ∪ A) = C := by
      ext l
      rw [take,mem_filter,mem_union]
      constructor
      · rintro ⟨f,g⟩
        exact f.resolve_right fun a => by
          obtain ⟨k,z,b⟩ := sits acct h (Set.sdiff_subset.trans sub) _ a
          exact Set.disjoint_left.mp (acct.dis (sub z.1) u z.2) b g
      exact fun g => ⟨Or.inl g,(acct.price _ u v).1 g⟩
    refine ⟨_,_,_,_,_,_,p.symm ▸ c,h,e,?_⟩
    intro i k z
    ext l
    rw [take,take,mem_filter,mem_filter,mem_union]
    exact ⟨fun a => ⟨a.1.resolve_left fun h =>
      Set.disjoint_left.mp (acct.dis k u z) a.2 ((acct.price _ u v).1 h),a.2⟩,
      fun a => ⟨Or.inr a.1,a.2⟩⟩

  obtain ⟨_,_,_,h⟩ := trim sound acct (T:=S \ {m}) q sub
    fun i k l z g => ⟨k,fun e => n ⟨l,z,(show i = m from e) ▸ g⟩⟩
  refine ⟨_,1,_,_,_,_,?_,h,(one_mul _).symm,fun _ _ _ => rfl⟩
  have p : take own m B = ∅ := by
    apply eq_empty_of_forall_notMem
    intro l z
    exact n ⟨_,(mem_filter.mp z).1,(mem_filter.mp z).2⟩
  rw [p]
  exact ⟨_,_,_,acct.blank m u⟩

include sound acct in
theorem unroll (q : Use Q S B w b X Y)
    (l : List ↥T) (sub : T ⊆ R)
    (all : ∀ i ∈ S, ∃ j ∈ l, j.val = i) (d : l.Nodup) :
    ∃ t : ↥T → Channel F N,
      (∀ j ∈ l, Value Q j.val (take own j.val B) (t j)) ∧
      (l.map t).prod = Y := by
  induction l generalizing S B w b X Y with
  | nil =>
    refine ⟨fun _ => 1,fun _ g => by simp at g,?_⟩
    have a : S = ∅ := Set.eq_empty_of_forall_notMem fun i g => by
      obtain ⟨_,h,_⟩ := all i g
      simp at h
    subst S
    cases q with
    | empty => simp
    | take h => exact False.elim h
  | cons j l ih =>
    have ss : S ⊆ R := by
      intro i h
      obtain ⟨k,_,rfl⟩ := all i h
      exact sub k.prop
    obtain ⟨A,x,w',b',X',Y',v,e,p,u⟩ := extract sound acct q ss (sub j.prop)
    have rest : ∀ i ∈ S \ {j.val}, ∃ k ∈ l, k.val = i := by
      intro i h
      obtain ⟨k,m,rfl⟩ := all _ h.1
      exact ⟨_,(List.mem_cons.mp m).resolve_left fun z => h.2 (congrArg Subtype.val z),rfl⟩
    obtain ⟨n,dl⟩ := List.nodup_cons.mp d
    obtain ⟨t,g,f⟩ := ih e rest dl
    refine ⟨Function.update t j x,?_,?_⟩

    · intro k hk
      rcases List.mem_cons.mp hk with rfl|a
      · rw [Function.update_self]
        exact v
      have z : k.val ≠ j.val := fun m => n ((Subtype.ext m : k = j) ▸ a)
      rw [Function.update_of_ne (fun h => z (congrArg Subtype.val h)),
        u _ (sub k.prop) z]
      exact g _ a
    rw [List.map_cons,List.prod_cons,Function.update_self,skip l _ _ _ n,f,p]

end NR15.Flag.Ordered
