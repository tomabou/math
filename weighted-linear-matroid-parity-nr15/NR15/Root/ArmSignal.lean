import NR15.Root.NoSignal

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

variable {J₁ J₂ J₃ : Net.Plan}

structure Arm (X D : Finset ℕ) (x : Sheet F) (J : Net.Plan) (i j : ℕ) : Prop where
  hub : i ∈ x.named
  low : i < j
  height : ceiling X ≤ j
  arm : j ∈ x.lead ∨ Dormant j x
  prev : ∀ u ∈ J, u.1 < j ∧ u.2 < j

structure Event (X D : Finset ℕ) (x : Sheet F) (J : Net.Plan)
    (y : Sheet F) (L : Log F) (i j : ℕ) (z : Sheet F) (M : Log F) : Prop where
  issued : Issued X D x
  arm : Arm X D x J i j
  prior : Course X D x J y L
  advance : Advanced X D y i j z M

structure Signal (x : Sheet F) (D : Finset ℕ) (j : ℕ) (θ : ℕ → F) : Prop where
  primary : ∀ l ∈ x.named ∪ D, l ≠ j → θ l = 0
  dormant : j ∈ D → ∀ l, l ≠ j → θ l = 0

def Unit (x : Sheet F) (D : Finset ℕ) (y z : Sheet F) (i j : ℕ) (L M : Log F) :=
  ∃ P e Q, M = P ++ e :: Q ∧
    (∀ θ : ℕ → F, Listens x z θ → Signal x D j θ →
      Stops θ L ∧ Stops θ P ∧ route θ e.1 = θ j ∧ Stops θ Q ∧ Dead z θ) ∧
    (Clear y z j (y.link i) → Correction y z j (y.link i) e.1 Q)

variable (p₀ : Event X D x J y L i j z M)
include p₀

theorem Event.ext : Extends y z := (p₀.advance.test.feed p₀.prior.done).ext
theorem Event.after : Good X z := (p₀.advance.test.feed p₀.prior.done).good
theorem Event.hub : i ∈ y.named := p₀.prior.ext.sub p₀.arm.hub
theorem Event.hub_not : i ∉ D := fun h =>
  p₀.issued.away h p₀.prior.script.grow p₀.hub
theorem Event.low : y.link i < j := (p₀.prior.done.all i).trans_lt p₀.arm.low

theorem Event.soon (a : j ∈ x.lead) :
    j ∈ y.lead ∧ j ∈ x.named ∧ j ∉ D := by
  have b := (p₀.issued.good.2.leaders_iff.mp a).1
  have r : Listens x y 0 := by simp [Listens,route]
  have t : Alone x j 0 := by constructor <;> intros <;> rfl
  have d : j ∉ D := fun h => p₀.issued.away h p₀.prior.script.grow (p₀.prior.ext.sub b)
  exact ⟨(p₀.prior.reserved a p₀.arm.height p₀.arm.prev t r).1,b,d⟩

theorem Event.awake (a : j ∈ x.lead) :
    Pulse y z j (y.link i) M ∧ j ∉ z.lead ∧ z.link i = z.link j := by
  obtain ⟨l,_,v⟩ := p₀.soon a
  have u := (p₀.prior.done.2.leaders_iff.mp l).2
  have o : y.link i < y.link j := by rw [u]; exact p₀.low
  obtain ⟨t,b⟩ := p₀.advance.test.distinct p₀.hub_not v o.ne
  have q := t.1.swap.pulse o
  rw [u] at q
  refine ⟨q,?_,(b.endAt p₀.prior.done).2⟩
  intro m
  have d := (mem_erase.mp (t.1.1.1 m)).1
  rw [max_eq_right o.le,u] at d
  exact d rfl

theorem Event.signal (a : j ∈ x.lead) (s : Signal x D j θ) :
    Alone x j θ ∧ Alone y j θ ∧ Dead z θ := by
  obtain ⟨_,_,v⟩ := p₀.soon a
  have p : Alone x j θ := by
    refine ⟨?_,fun _ m => s.primary _ (mem_union_left _
      (p₀.issued.good.2.leaders_iff.mp m).1)⟩
    intro l m
    rw [p₀.issued.live] at m
    exact s.primary _ (mem_union_right _ m) (fun t => v (t ▸ m))
  have q : Alone y j θ := ⟨fun _ m => p.dedicated _ (p₀.prior.ext.live m),
    fun _ m => p.solo _ (p₀.prior.sub m)⟩
  exact ⟨p,q,fun h m => q.solo h (p₀.advance.test.lead m)
    (fun z => (p₀.awake a).2.1 (z ▸ m)),fun _ m => q.dedicated _ (p₀.ext.live m)⟩

theorem Event.normal (a : j ∈ x.lead) : Unit x D y z i j L M := by
  obtain ⟨P,v,Q,h,u,d⟩ := (p₀.awake a).1
  refine ⟨P,v,Q,h,?_,d⟩
  intro θ m t
  obtain ⟨g,w,p⟩ := p₀.signal a t
  obtain ⟨q,f,r⟩ := u θ (m.suffix p₀.prior.ext) w
  exact ⟨(p₀.prior.reserved a p₀.arm.height p₀.arm.prev g (m.prefix p₀.ext)).2,q,f,r,p⟩

theorem Event.direct (b : Dormant j x) : Unit x D y z i j L M := by
  obtain ⟨d,l⟩ := p₀.prior.absent p₀.arm.prev b
  have h : j ∈ D := p₀.issued.live ▸ b.2
  obtain ⟨g,P,m⟩ := p₀.advance.test.gone d.2 p₀.hub_not h (p₀.issued.away h p₀.prior.script.grow)
  refine ⟨[],(Symbol.direct F j,shell P),[],m,?_,?_⟩
  · intro θ _ t
    have q := t.dormant h
    refine ⟨l.quiet q,by simp [Stops],by simp [route,Symbol.direct],by simp [Stops],?_,?_⟩
    · intro i m
      exact q i (fun e => (p₀.prior.done.1.separate _ d.2).2.2
        (e ▸ (p₀.prior.done.2.leaders_iff.mp (p₀.advance.test.lead m)).1))
    exact fun _ m => q _ (fun e => g (e ▸ m))
  exact fun _ => ⟨0,fun _ _ => by simp [route,Symbol.direct],by simp⟩

theorem Event.unit : Unit x D y z i j L M := p₀.arm.arm.elim p₀.normal p₀.direct

end Sheet
end Symbol
end NR15.Root.Flag
