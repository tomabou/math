import NR15.Root.Dormant

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}


variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {v₀ : ℕ → I → F} {g₀ : I → F}

variable {a₀ b₀ : ℕ} {θ : ℕ → F}

theorem sleep (X : Finset ℕ) : Induction X (Sleep (F:=F)) := by
  constructor
  · intro x y i j L p; exact p
  · intro x i j P Q r Z L a s l d
    obtain ⟨_,M,_,w,rfl⟩ := s.log
    obtain ⟨u,v⟩ := sweep_asleep w d.2 (fun t => t (a.quiet (r:=r) d).2.2)
    have b : Separate l M := v
    refine ⟨⟨d.1,u⟩,(b.add ?_).raise _⟩
    intro e m
    obtain rfl := List.mem_singleton.mp m
    have n := (a.good.1.separate _ d.2).2.2
    exact ⟨fun t => n (t ▸ a.late),fun t => n (t ▸ a.early)⟩
  · intro x y z i j P Q k Z L M H a s p₁ v p₂ w l d
    obtain ⟨_,_,_,_,b⟩ := s.log
    obtain ⟨m,u⟩ := sweep_asleep b d.2 (by
      have q := a.quiet (r:=0) d; simp [touched,q.1,q.2.1])
    obtain ⟨h,t⟩ := v l ⟨d.1,m⟩
    obtain ⟨o,n⟩ := w l h
    exact ⟨o,((Separate.add u ((Separate.raise t {k}).add n)).raise _)⟩
  intro x y z i j P Q r k Z L M H a s p₁ v p₂ w l d
  obtain ⟨_,_,_,_,b⟩ := s.log
  obtain ⟨m,u⟩ := sweep_asleep b d.2 (by
    have q := a.quiet (r:=r) d; simp [touched,q.2.1,q.2.2])
  obtain ⟨h,t⟩ := v l (a.dormant_loan d m)
  obtain ⟨o,n⟩ := w l h
  exact ⟨⟨o.1,o.2⟩,((Separate.add u ((Separate.raise t {k}).add n)).raise _)⟩

theorem Induction.and {B C : Property F} (a : Induction X B) (b : Induction X C) :
    Induction X (fun x i j y L => B x i j y L ∧ C x i j y L) := by
  constructor
  · intro x y i j L p; exact ⟨a.swap p.1,b.swap p.2⟩
  · intro x i j P Q r Z L h s; exact ⟨a.leaf h s,b.leaf h s⟩
  · intro x y z i j P Q k Z L M H h s p₁ v p₂ w
    exact ⟨a.straight h s p₁ v.1 p₂ w.1,b.straight h s p₁ v.2 p₂ w.2⟩
  intro x y z i j P Q r k Z L M H h s p₁ v p₂ w
  exact ⟨a.shift h s p₁ v.1 p₂ w.1,b.shift h s p₁ v.2 p₂ w.2⟩

structure Advanced (X D : Finset ℕ) (x : Sheet F) (i j : ℕ) (y : Sheet F) (L : Log F) :
    Prop where
  test : Test X D x i j y L
  asleep : ∀ l, l ≠ i → l ≠ j → Dormant l x → Dormant l y ∧ Separate l L

theorem Advanced.swap (u : Advanced X D x i j y L) : Advanced X D x j i y L :=
  ⟨u.test.swap,fun l m t => u.asleep l t m⟩
theorem Advanced.id (u : Test X D x i j x []) : Advanced X D x i j x [] :=
  ⟨u,fun _ _ _ d => ⟨d,by simp [Separate]⟩⟩
theorem advanced (g : Good X x)
    (m : i ∈ x.named ∪ D) (v : j ∈ x.named ∪ D) :
    ∃ y L, Advanced X D x i j y L := by
  have f (a b) (l : a ∈ D) (r : b ∈ x.named) : ∃ y L, Advanced X D x a b y L := by
    by_cases t : a ∈ x.live
    · obtain ⟨_,c⟩ := g.chain (x.cols b)
      refine ⟨_,_,.fired l t r c,?_⟩
      intro k h _ d
      exact ⟨⟨d.1,mem_erase.mpr ⟨h,d.2⟩⟩,fun _ u => by
        obtain rfl := List.mem_singleton.mp u
        exact ⟨h.symm,h.symm⟩⟩
    exact ⟨_,_,.id (.removed l t)⟩
  rcases mem_union.mp m with h|h <;> rcases mem_union.mp v with t|t
  · by_cases e : x.link i = x.link j
    · exact ⟨_,_,.id (.same h t e)⟩
    have a := (details X (F:=F)).and (sleep X)
    obtain ⟨_,_,p,u,s⟩ := a.both (a.run (ceiling X)) g h t e
      (before_limit _ _ _ _) (before_limit _ _ _ _)
    exact ⟨_,_,.call h t e p u,fun k _ _ => s k⟩
  · obtain ⟨_,_,p⟩ := f _ _ t h; exact ⟨_,_,p.swap⟩
  · exact f _ _ h t
  exact ⟨_,_,.id (.only h t)⟩

end Sheet
end Symbol
end NR15.Root.Flag
