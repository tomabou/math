import NR15.Root.ExceptionTime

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

theorem Test.single (p : Test X D x i j y L) (a : j ∈ x.live) (d : i ∉ D)
    (u : j ∉ x.named) : y = x.shrink (x.live.erase j) := by
  suffices ∀ i j y L, Test X D x i j y L →
      ((j ∈ x.live → i ∉ D → j ∉ x.named → y = x.shrink (x.live.erase j)) ∧
       (i ∈ x.live → j ∉ D → i ∉ x.named → y = x.shrink (x.live.erase i))) from
    (this _ _ _ _ p).1 a d u
  intro i j y L q
  induction q with
  | swap _ ih => exact ih.symm
  | same m v _ | call m v _ _ _ =>
    exact ⟨fun _ _ w => False.elim (w v),fun _ _ w => False.elim (w m)⟩
  | fired m _ _ _ =>
    exact ⟨fun _ w => False.elim (w m),fun _ _ _ => rfl⟩
  | removed m q =>
    exact ⟨fun _ w => False.elim (w m),fun h => False.elim (q h)⟩
  | only m v =>
    exact ⟨fun _ w => False.elim (w m),fun _ w => False.elim (w v)⟩

def sideLog (X : Finset ℕ) (y z : Sheet F) (i j : ℕ) (θ : ℕ → F) (M : Log F) :=
  if odd X y z i j then M else dark θ M

def reserved (x : Sheet F) (j : ℕ) := if j ∈ x.lead then x.black j else 0
def exceptionCost (X : Finset ℕ) (y z : Sheet F) (i j : ℕ) :=
  (odd X y z i j && decide (y.ink j = true)).toNat

variable (p₀ : Event X D x J y L i j z M)
include p₀

theorem Event.dedicated (m : Dormant j x) :
    z = y.shrink (y.live.erase j) ∧ odd X y z i j = false := by
  have a := (p₀.prior.absent p₀.arm.prev m).1
  have n := (p₀.prior.done.1.separate _ a.2).2.2
  have u := p₀.advance.test.single a.2 p₀.hub_not n
  refine ⟨u,?_⟩
  rw [u]
  exact decide_eq_false (lt_irrefl _)

theorem Event.color (u : odd X y z i j = true) :
    j ∈ x.lead ∧ y.ink j = x.ink j := by
  rcases p₀.arm.arm with q|q
  · exact ⟨q,p₀.prior.ext.mono _ (p₀.soon q).2.1⟩
  rw [(p₀.dedicated q).2] at u
  contradiction

theorem Event.fee (c : Charged X D y i j z M)
    (s : Signal x D j θ) (t : Listens y z θ) (n : θ j ≠ 0) :
    z.account + z.lights (sideLog X y z i j θ M) + 2 * reserved x j ≤
      y.account + exceptionCost X y z i j := by
  rcases p₀.arm.arm with q|q
  · obtain ⟨w,m,v⟩ := p₀.soon q
    have a := (p₀.prior.done.2.leaders_iff.mp w).1
    have h := p₀.low
    have l : y.link i < y.link j := by rw [p₀.mark]; exact h
    have b : y.black j = x.black j := p₀.prior.ext.black m
    rw [reserved,if_pos q,sideLog]
    split
    next d =>
      have e := (p₀.advance.test.distinct p₀.hub_not v l.ne).2.paid
      rw [max_eq_right l.le,p₀.mark,b] at e
      have r : exceptionCost X y z i j = x.black j := by
        rw [← b]; simp [exceptionCost,d,black]
      rw [r]; omega
    have e := c.reserve p₀.hub a l.ne
    rw [max_eq_right l.le,p₀.mark] at e
    have u := e.bound t (p₀.signal q s).2.1 n
    rw [b] at u
    exact u.trans (Nat.le_add_right ..)
  have b := (p₀.prior.absent p₀.arm.prev q).1
  have h : j ∈ D := p₀.issued.live ▸ q.2
  obtain ⟨_,P,m⟩ := p₀.advance.test.gone b.2 p₀.hub_not h (p₀.issued.away h p₀.prior.script.grow)
  have r : j ∉ x.lead := fun u => (p₀.issued.good.1.separate _ q.2).2.2
    (p₀.issued.good.2.leaders_iff.mp u).1
  rw [sideLog,if_neg (by simp [(p₀.dedicated q).2]),m,reserved,if_neg r]
  simp only [dark,fired,List.filter_cons,route,Symbol.direct,smul_eq_mul,zero_mul,sub_zero,
    decide_eq_true_eq,ite_eq_right n,List.filter_nil,lights_empty,add_zero,mul_zero]
  rw [(p₀.dedicated q).1]
  exact Nat.le_add_right _ _

end Sheet
end Symbol
end NR15.Root.Flag
