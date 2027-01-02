import NR15.Root.PacketUnique

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Net
open NR15.DP
variable {f g x y w : I → F} {L M : List (Gate I F)}
  {P V R Q : Finset ℕ} {A : Columns F}
  {D : ℕ → I → F} {a b c d : Col F} {r : F} {i j k : ℕ}

variable {u v : Token I F} {X Y : List (Token I F)} {E B : Deck I F}
    {η : ℕ → Finset I}


def support (η : ℕ → Finset I) (P : Finset ℕ) := P.biUnion η

structure StackOK (V : Finset ℕ) (A : Columns F) (D : ℕ → I → F) (η : ℕ → Finset I)
    (R : Finset ℕ) (B : Deck I F) : Prop where
  order : descending B
  bound : ∀ b ∈ B, b.2 ⊆ R
  tags : ∀ b ∈ B, b.1.2 = support η b.2
  run : ∀ b ∈ B, Trail V A D b.2 b.1.1
  find : ∀ P ⊆ R, ∀ a b x y, Pair V A a b P → Links D P a x → Links D P b y →
    ∃ w ∈ B, w.2 = P

def base (I F : Type) : Deck I F := [(skip I F,{0,1})]

theorem initial (m : 0 ∉ V) (n : 1 ∉ V) (q : η 0 = ∅) (w : η 1 = ∅) :
    StackOK V A D η {0,1} (base I F) := by
  refine ⟨by simp [descending,base],?_,?_,?_,?_⟩
  · simp [base]
  · simp [base,support,q,w,skip]
  · intro b u
    obtain rfl := List.mem_singleton.mp u
    exact .base m n
  intro P h a b x y e _ _
  have l : 2 ≤ P.card := e.two.symm.trans_le (card_le_card sdiff_subset)
  have r := eq_of_subset_of_card_le h (by simpa)
  exact ⟨_,List.mem_cons_self,r.symm⟩

variable (p : Packet K V A D η R X) (z : StackOK V A D η R B)
include p z

theorem StackOK.cover (g : P ⊆ R ∪ Net.tags X)
    (r : Pair V A a b P) (t : Links D P a x) (w : Links D P b y) :
    ∃ d ∈ batch K B X, d.2 = P := by
  by_cases m : P ⊆ R
  · obtain ⟨d,q,v⟩ := z.find _ m _ _ _ _ r t w
    exact ⟨d,mem_batch.mpr (.inl q),v⟩
  obtain ⟨k,h,l⟩ := not_subset.mp m
  obtain ⟨u,v,rfl⟩ := mem_tags.mp ((mem_union.mp (g h)).resolve_left l)
  have c : P.erase u.2 ⊆ R := by
    intro j s
    obtain ⟨d,m⟩ := mem_erase.mp s
    rcases mem_union.mp (g m) with n|n
    · exact n
    obtain ⟨v',e,rfl⟩ := mem_tags.mp n
    exact (d (p.unique g r t w e v m h)).elim
  have a₀ := (step (notMem_erase _ _) (p.transit _ v) (p.quiet c v)).mp
    (show Pair V A a b (insert u.2 (P.erase u.2)) by rwa [insert_erase h])
  obtain ⟨d,q,e⟩ := z.find _ c _ _ _ _ a₀ ((p.column _ v).restrict c)
    ((t.wedge w h).restrict (erase_subset ..))
  exact ⟨_,mem_batch.mpr (.inr ⟨u,v,d,q,rfl⟩),
    show insert u.2 d.2 = P by rw [e,insert_erase h]⟩

theorem StackOK.advance : StackOK V A D η (R ∪ Net.tags X) (batch K B X) := by
  refine ⟨descent z.order p.order (fun u m b n i j => p.later _ m _ (z.bound b n j)),
    ?_,?_,?_,fun _ m _ _ _ _ => z.cover p m⟩
  · intro b m
    rcases mem_batch.mp m with t|⟨u,v,c,n,rfl⟩
    · exact (z.bound _ t).trans subset_union_left
    exact insert_subset (mem_union_right _ (mem_tags.mpr ⟨u,v,rfl⟩))
      ((z.bound _ n).trans subset_union_left)
  · intro b m
    rcases mem_batch.mp m with t|⟨u,v,c,n,rfl⟩
    · exact z.tags _ t
    change c.1.2 ∪ u.1.2 = support η (insert u.2 c.2)
    rw [z.tags c n,← p.value _ v,support,support,biUnion_insert,union_comm]
  intro b m
  rcases mem_batch.mp m with t|⟨u,v,c,n,rfl⟩
  · exact z.run _ t
  change Trail V A D (insert u.2 c.2) (c.1.1 ++ [(u.1.1.1,emits K u.1.1.2)])
  rw [← p.row _ v]
  exact .snoc (z.run c n) (p.transit _ v) (fun m => p.notMem v (z.bound _ n m))
    ((p.column _ v).restrict (z.bound _ n)) (p.quiet (z.bound _ n) v)

end Net
end NR15.Root.Flag
