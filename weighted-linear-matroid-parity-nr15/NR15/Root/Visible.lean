import NR15.Root.Barrier

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


variable {L M D : List (Gate I F)}


theorem seen_cat :
    Seen (L++M) f x ↔ Seen M f x ∨
      ∃ v ∈ L, Seen M v.2 x ∧ ∃ P D, L = P ++ v :: D ∧ Seen P f v.1 := by
  induction L generalizing f with
  | nil => simp
  | cons v L ih =>
    rw [List.cons_append,Seen,ih,ih]
    constructor
    · rintro ((a|⟨u,m,h,P,D,b,p⟩)|⟨e,k|⟨u,m,h,P,D,b,p⟩⟩)
      · exact .inl a
      · exact .inr ⟨u,.tail _ m,h,v::P,D,by rw [b]; rfl,.inl p⟩
      · exact .inr ⟨v,List.mem_cons_self,k,[],L,rfl,e⟩
      exact .inr ⟨u,.tail _ m,h,v::P,D,by rw [b]; rfl,.inr ⟨e,p⟩⟩
    rintro (u|⟨u,m,h,P,D,b,p⟩)
    · exact .inl (.inl u)
    cases P with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at b
      obtain ⟨rfl,rfl⟩ := b
      exact .inr ⟨p,.inl h⟩
    | cons w P =>
      simp only [List.cons_append,List.cons.injEq] at b
      obtain ⟨rfl,rfl⟩ := b
      have a : u ∈ P ++ u :: D := by simp
      rw [Seen] at p
      rcases p with u'|⟨e,k⟩
      · exact .inl (.inr ⟨u,a,h,P,D,rfl,u'⟩)
      exact .inr ⟨e,.inr ⟨u,a,h,P,D,rfl,k⟩⟩

theorem seen_last : Seen L f x ↔ f ⬝ᵥ x ≠ 0 ∨
    ∃ P v D, L = P ++ v :: D ∧ Seen P f v.1 ∧ v.2 ⬝ᵥ x ≠ 0 := by
  rw [← List.append_nil L,seen_cat,List.append_nil]
  simp only [Seen]
  constructor
  · rintro (a|⟨v,_,n,P,D,s,p⟩)
    · exact .inl a
    exact .inr ⟨P,v,D,s,p,n⟩
  rintro (a|⟨P,v,D,rfl,p,n⟩)
  · exact .inl a
  exact .inr ⟨v,by simp,n,P,D,rfl,p⟩

theorem Seen.direct (h : f ⬝ᵥ x ≠ 0) (L : List (Gate I F)) : Seen L f x :=
  seen_last.mpr (.inl h)

theorem Seen.more (h : Seen L f x) (M : List (Gate I F)) : Seen (L++M) f x := by
  rw [seen_last] at h ⊢
  rcases h with h|⟨P,v,D,rfl,p,n⟩
  · exact .inl h
  exact .inr ⟨P,v,D++M,by simp,p,n⟩

theorem Seen.relay (h : Seen L f z) (m : (z,d) ∈ M)
    (b : d ⬝ᵥ x ≠ 0) : Seen (L++M) f x := by
  obtain ⟨C,D,rfl⟩ := List.append_of_mem m
  exact seen_last.mpr (.inr ⟨L++C,(z,d),D,by simp,h.more C,b⟩)

def ReachRow (L : List (Gate I F)) (f g : I → F) := ∀ x, g ⬝ᵥ x ≠ 0 → Seen L f x

theorem Seen.source (t : Seen L f x) : ∃ g, ReachRow L f g ∧ g ⬝ᵥ x ≠ 0 := by
  rcases seen_last.mp t with a|⟨P,v,D,rfl,p,n⟩
  · exact ⟨f,fun _ t => .direct t _,a⟩
  exact ⟨v.2,fun _ u => seen_last.mpr (.inr ⟨P,v,D,rfl,p,u⟩),n⟩

end NR15.Root.Flag
