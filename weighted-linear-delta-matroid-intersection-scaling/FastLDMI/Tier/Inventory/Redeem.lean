import FastLDMI.Tier.Inventory.Split

/-! # Exact withdrawal at a held node -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Inventory
open Polar Arbor Batch
noncomputable section

variable {V K U : Type} [DecidableEq V] [Fintype V]
  {C D L R : V → Prop} {Y Z : Bin V K} {d : Disk V K}
  {i j h : V} {m a b p q : ℕ}


theorem Account.redeem (u : Account m Y C a b)
    (t : C h) (g : Pinned Y C h) (r : Y.read h = some d) :
    m ≤ size C ∧ ∃ p q, Account m (Y.under h) C p q ∧
      a = p + 1 + width C d ∧ b = q + (size C)^2 := by
  induction u with
  | free z =>
    have e := g h t
    rw [z _ t] at e
    contradiction
  | @keep Y C i v p q c pin read large inner _ =>
    have e := pin h t
    rw [g _ t] at e
    cases Option.some.inj e
    rw [read] at r
    cases Option.some.inj r
    exact ⟨large,p,q,inner,rfl,rfl⟩
  | @join Y C L R a b p q s l r' il ir =>
    rcases (s.1 h).mp t with x|x
    · have n : ∀ i, ¬R i := fun i v => s.2 h x (r'.locate v (g _ (s.right _ v)))
      have e : C = L := by ext i; exact ⟨fun a => ((s.1 i).mp a).resolve_right (n i),s.left _⟩
      obtain ⟨p₀,q₀⟩ := r'.empty fun i z => (n i z).elim
      rw [e,p₀,q₀,Nat.add_zero,Nat.add_zero]
      exact il x (fun i y => g i (s.left _ y)) r
    have n : ∀ i, ¬L i := fun i v => s.2 h (l.locate v (g _ (s.left _ v))) x
    have e : C = R := by ext i; exact ⟨fun a => ((s.1 i).mp a).resolve_left (n i),s.right _⟩
    obtain ⟨a₀,b₀⟩ := l.empty fun i z => (n i z).elim
    rw [e,a₀,b₀,Nat.zero_add,Nat.zero_add]
    exact ir x (fun i y => g i (s.right _ y)) r

theorem Account.unique (u : Account m Y C a b) (v : Account m Y C p q) : a = p ∧ b = q := by
  induction u generalizing p q with
  | free t =>
    obtain ⟨a,b⟩ := v.empty t
    exact ⟨a.symm,b.symm⟩
  | keep root pin r _ _ ih =>
    obtain ⟨_,p,q,u,e,f⟩ := v.redeem root pin r
    obtain ⟨g,k⟩ := ih u
    exact ⟨by omega,by omega⟩
  | @join Y C L R a b p' q' s l r il ir =>
    have t : Closed C Y L := by
      intro i j ci owner
      rcases (s.1 _).mp ci with m|m
      · exact iff_of_true m (l.locate m owner)
      exact iff_of_false (fun y => s.2 _ y m) (fun y => s.2 _ y (r.locate m owner))
    obtain ⟨a,b,p,q,al,ar,x,y⟩ := v.partition s t
    obtain ⟨u,w⟩ := il al
    obtain ⟨e,f⟩ := ir ar
    exact ⟨by omega,by omega⟩

theorem Account.refine (u : Account m Y C a b) (v : Account m Z D p q)
    (cl : Closed C Y D) (s : ∀ i, D i → C i)
    (same : SameBank (fun i => C i ∧ ¬D i) Y Z) :
    ∃ c d k l, Account m Y D c d ∧ Account m Z C k l ∧
      k+c = a+p ∧ l+d = b+q := by
  have e : DisjointUnion C D (fun i => C i ∧ ¬D i) :=
    ⟨fun i => by specialize s i; tauto,fun i h y => y.2 h⟩
  obtain ⟨x,y,t,z,f,g,u,w⟩ := u.partition e cl
  exact ⟨_,_,_,_,f,.join e v (g.same same),by omega,by omega⟩
end
end FastLDMI.Tier.Inventory
