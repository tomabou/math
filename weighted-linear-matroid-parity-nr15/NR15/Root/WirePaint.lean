import NR15.Root.WireCount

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

variable {α : Type} {v₀ : ℕ → I → F} {line tone : ℕ → α} {shade : I → α}

def inherit_ (x y : Sheet F) (tone : ℕ → α) (i : ℕ) : α :=
  if _ : x.free ≤ i ∧ i < y.free ∧ (y.expression i).1 < i then
    inherit_ x y tone (y.expression i).1 else tone i
termination_by i

theorem inherit_old (m : i < x.free) (tone : ℕ → α) :
    inherit_ x y tone i = tone i := by
  rw [inherit_,dif_neg (fun a => m.not_ge a.1)]

theorem Grows.next (t : Grows X x y) (m : i ∈ y.named) (q : i ∉ x.named)
    (tone : ℕ → α) : inherit_ x y tone i = inherit_ x y tone (y.expression i).1 := by
  obtain ⟨a,b⟩ := ((t.count i).mp m).resolve_left q
  rw [inherit_,dif_pos ⟨a,b,(t.new _ m q).early.1⟩]

def Monotone (X : Finset ℕ) (x : Sheet F) (line tone : ℕ → α) (i : ℕ) :=
  ∀ l ∈ normal X, x.cols i l ≠ 0 → tone i = line l

def Paint (shade : I → α) (c : α) (v : I → F) :=
  ∀ i, v i ≠ 0 → shade i = c

structure Paints (X D : Finset ℕ) (x : Sheet F) (v : ℕ → I → F)
    (line tone : ℕ → α) (shade : I → α) : Prop where
  match_ : ∀ i ∈ x.named, Monotone X x line tone i
  single : ∀ i ∈ x.named ∪ D, Paint shade (tone i) (v i)

theorem Source.matched (p : Source X x t) (h : Monotone X x line tone t.1)
    (g : Monotone X x line tone t.2.1) (r : t.2.2 ≠ 0) : tone t.1 = tone t.2.1 := by
  obtain ⟨l,m,v,w⟩ := p.same r
  exact (h _ m v).trans (g _ m w).symm

theorem Source.paint (p : Source X x t) (h : Monotone X x line tone t.1)
    (g : Monotone X x line tone t.2.1) (a : Paint shade (tone t.1) (v₀ t.1))
    (b : Paint shade (tone t.2.1) (v₀ t.2.1)) :
    Paint shade (tone t.1) (route v₀ t) := by
  intro i m
  by_cases c : v₀ t.1 i = 0
  · have q : t.2.2 ≠ 0 ∧ v₀ t.2.1 i ≠ 0 := by
      by_contra! u
      apply m
      by_cases z : t.2.2 = 0
      · simp [route,z,c]
      simp [route,u z,c]
    exact (b i q.2).trans (p.matched h g q.1).symm
  exact a i c

variable (g₀ : Issued X D x) (b₀ : Grows X x y)
    (p₀ : Paints X D x v₀ line tone shade)
include g₀ b₀ p₀

theorem Paints.next (m : i ∈ y.named) :
    Monotone X y line (inherit_ x y tone) i ∧
    Paint shade (inherit_ x y tone i) (compute x y v₀ i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases q : i ∈ x.named
    · have l := g₀.good.1.early _ q
      constructor
      · intro k v u
        rw [b₀.ext.values _ q] at u
        rw [inherit_old l]
        exact p₀.match_ i q _ v u
      rw [inherit_old l,compute_old l]
      exact p₀.single _ (mem_union_left _ q)
    have t := b₀.new _ m q
    obtain ⟨c,u⟩ := ih _ t.early.1 t.source.refs.1
    obtain ⟨d,v⟩ := ih _ t.early.2 t.source.refs.2
    constructor
    · intro l n s
      rw [b₀.next m q]
      rcases t.values _ n s with w|⟨r,w⟩
      · exact c _ n w
      exact (t.source.matched c d r).trans (d _ n w)
    rw [b₀.next m q,g₀.read m b₀ v₀]
    exact t.source.paint c d u v

theorem Paints.output (u : Licensed X D y L) (m : e ∈ L) :
    Paint shade (inherit_ x y tone e.1.1) (route (compute x y v₀) e.1) := by
  rcases u e m with a|⟨n,r⟩
  · obtain ⟨t,v⟩ := p₀.next g₀ b₀ a.refs.1
    obtain ⟨d,w⟩ := p₀.next g₀ b₀ a.refs.2
    exact a.paint t d v w
  have q := mem_union_right x.named n
  simpa [route,r,inherit_old (g₀.old q),compute_old (g₀.old q)] using p₀.single _ q

end Sheet
end Symbol
end NR15.Root.Flag
