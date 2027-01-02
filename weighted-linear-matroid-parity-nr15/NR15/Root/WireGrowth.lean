import NR15.Root.LoanWire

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

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

def Scoped (X D : Finset ℕ) (x : Sheet F) (i j : ℕ) (y : Sheet F) (L : Log F) :=
  x.live ⊆ D → Growth X D x i j y L

theorem induction (X D : Finset ℕ) : Induction X (Scoped X D (F:=F)) := by
  constructor
  · intro x y i j L e; exact e
  · intro x i j P Q r Z L a s h
    obtain ⟨W,M,_,v,rfl⟩ := s.log
    have f := (a.leafEffect s).ext
    refine ⟨Grows.same f rfl rfl,((Licensed.sweep v h _ _).add ?_).raise _⟩
    intro e m
    obtain rfl := List.mem_singleton.mp m
    exact .inl ((a.from_silent s).ext f)
  · intro x y z i j P Q k Z L M H a s p₁ v p₂ w h
    obtain ⟨_,_,_,_,b⟩ := s.log
    obtain ⟨g,m⟩ := v (b.sub.trans h)
    obtain ⟨g',m'⟩ := w (p₁.ext.live.trans (b.sub.trans h))
    exact ⟨(Grows.same (shrink_ext b.sub) rfl rfl).trans (g.trans g'),
      ((Licensed.sweep b h _ _).add (((m.ext p₂.ext).raise {k}).add m')).raise _⟩
  intro x y z i j P Q r k Z L M H a s p₁ v p₂ w h
  obtain ⟨_,_,_,_,b⟩ := s.log
  have d := a.loan_grows s
  have u := d.ext.live.trans h
  obtain ⟨g,m⟩ := v u
  obtain ⟨g',m'⟩ := w (p₁.ext.live.trans u)
  have f := join_ext z (x.link i) (z.link (x.link j))
  exact ⟨((d.trans g).trans g').trans (Grows.same f rfl rfl),
    (((Licensed.sweep b h _ _).add (((m.ext p₂.ext).raise {k}).add m')).raise _).ext f⟩

theorem grow_feed (g : Good X x) (m : i ∈ x.named ∪ D) (v : j ∈ x.named ∪ D)
    (b : x.live ⊆ D) :
    ∃ y L, Feed X D x i j y L ∧ Growth X D x i j y L := by
  have f (a b) (l : a ∈ D) (r : b ∈ x.named) :
      ∃ y L, Feed X D x a b y L ∧ Growth X D x a b y L := by
    by_cases t : a ∈ x.live
    · obtain ⟨_,c⟩ := g.chain (x.cols b)
      refine ⟨_,_,.direct g l t r c,Grows.same (shrink_ext (erase_subset ..)) rfl rfl,?_⟩
      exact fun e u => by
        obtain rfl := List.mem_singleton.mp u
        exact .inr ⟨l,rfl⟩
    exact ⟨_,_,.removed g l t,.refl _ _,by simp [Licensed]⟩
  rcases mem_union.mp m with h|h <;> rcases mem_union.mp v with t|t
  · by_cases e : x.link i = x.link j
    · exact ⟨_,_,.same g h t e,.refl _ _,by simp [Licensed]⟩
    obtain ⟨_,_,p,u⟩ := (induction X D).any g h t e
    exact ⟨_,_,.call g h t p,u b⟩
  · obtain ⟨_,_,p,u⟩ := f _ _ t h; exact ⟨_,_,p.swap,u⟩
  · exact f _ _ h t
  exact ⟨_,_,.only g h t,.refl _ _,by simp [Licensed]⟩

structure Script (X D : Finset ℕ) (x : Sheet F) (J : Net.Plan) (y : Sheet F)
    (L : Log F) : Prop where
  trace : Printed X D x J y L
  grow : Grows X x y
  logs : Licensed X D y L

theorem script (g : Good X x) (m : Named x D J) (b : x.live ⊆ D) :
    ∃ y L, Script X D x J y L := by
  induction J generalizing x with
  | nil => exact ⟨_,_,.endAt g,.refl _ _,by simp [Licensed]⟩
  | cons u J ih =>
    obtain ⟨a,d⟩ := m _ List.mem_cons_self
    obtain ⟨y,L,p,v,w⟩ := grow_feed g a d b
    have t := union_subset_union p.ext.sub (Subset.refl D)
    obtain ⟨z,M,q⟩ := ih p.good (fun h s => (m h (.tail _ s)).imp
      (fun a => t a) (fun d => t d)) (p.ext.live.trans b)
    exact ⟨_,_,.step p q.trace,v.trans q.grow,((w.ext q.grow.ext).raise _).add q.logs⟩

end Sheet
end Symbol
end NR15.Root.Flag
