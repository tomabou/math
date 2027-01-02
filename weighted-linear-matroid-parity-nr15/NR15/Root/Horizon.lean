import NR15.Root.Finishing
import NR15.Root.HighArm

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

variable {w : Sheet F} {k₀ : I}

variable {A₀ B₀ C₀ : Sequence I F} {u₀ : Note I F}

variable {f₀ : I → F} {ρ : I → ℕ} {D₁ E₁ : Sequence I F}
  {C : Block I F} {l₀ : I} {u U₁ : List I}
  {Rₚ : Real I (PathList I F)} {Uₚ : Cards I (PathList I F)} {T₁ : PathList I F}

def Entry (x : Sheet F) (f : I → F) (v : ℕ → I → F) (η : ℕ → Finset I)
    (R V : Finset ℕ) (J : Net.Plan) (C : Block I F) :=
  ∀ a : I → F, ∃ d : ℕ → I → F, d 0 = f ∧ d 1 = a ∧
    Net.Protocol R V (input x v a) d η (J.map (Net.actual (input x v a) η)) C

def Shut (K : Matrix I I F) (h : I → I) (f : I → F)
    (x : Sheet F) (v : ℕ → I → F) (η : ℕ → Finset I) (R V : Finset ℕ)
    (J : Net.Plan) (a : I) :=
  ∀ g, Net.Run R V (input x v g) η (J.map (Net.actual (input x v g) η)) none →
    ∀ S, Path.Choice h id S → a ∈ S → ¬Hit K S f g

theorem Entry.shut (e : Entry x f₀ v₀ η R V J
    (C ++ zip fold Uₚ (U₁.map (rowArm F l₀)))) (s : DNS.Spine.Stars K h)
    (d : Front K h ρ S (T ∪ U) Rₚ Uₚ T₁) (m : Arms h ρ T l₀ u)
    (v : S ∪ T ∪ U = univ) (r : Readout K h ρ f₀ U C)
    (b : Backdrop R V X D x.named x.cols) (t : U₁ ⊆ u) (k : k₀ ∈ U₁) :
    Shut K h f₀ x v₀ η R V J k₀ := by
  intro g q
  obtain ⟨D,a,p,n⟩ := e g
  have dg : Triangle R V (input x v₀ g) := by
    intro i m l q e
    unfold input
    rw [Function.update_of_ne ((b.past _ m).trans_le e).ne']
    exact b.dag _ m _ q e
  have w := n.run dg q
  rw [a,p] at w
  obtain ⟨j,l⟩ := fail_app w
  exact d.earlier s m v (r.skip _ j) t l _ k

theorem Shut.foot (p : Shut K h f₀ x v₀ η R V J k₀)
    (c : Canvas R V X D x v₀) (n : Named x D J) (q : Course X D x J y L) :
    Foot K h f₀ (sequence x y v₀ η L) k₀ :=
  fun g m => p g (q.failed c n m)

theorem Event.concludes (p : Event X D x J y L i j z M)
    (t : Shut K h f₀ x v₀ η R V (J ++ [(i,j)]) k₀) (a : Course X D z J₂ w H₀)
    (c : Canvas R V X D x v₀) (n : Named x D (J ++ [(i,j)])) :
    Foot K h f₀ (sequence x y v₀ η L ++ sequence x w v₀ η (raises {i} M)) k₀ := by
  have s := t.foot c n p.finish
  rw [← p.finish.stable p.issued a.ext,sequence_merge,
    p.prior.stable p.issued (p.ext.trans a.ext)] at s
  exact s

structure EarlierArm (K : Matrix I I F) (h : I → I) (f : I → F)
    (ρ : I → ℕ) (heavy : I → Prop) (W : Sequence I F) (k : I) : Prop where
  answer : ∀ P v D, W = P ++ v :: D → Lost (axis F k) P → v.1 k ≠ 0 →
      ∀ g, Lost g P → ∀ j, heavy j → ρ k < ρ j →
        ∀ S, Path.Choice h id S → j ∈ S → ¬ Hit K S f g

theorem priority {heavy : I → Prop}
    (m : ∀ k, heavy k → EarlierArm K h f₀ ρ heavy A₀ k) :
    NR15.Flag.Ordered.TF.Priority K h f₀ ρ A₀ heavy :=
  fun P v D e i d p t g l _ => (m _ d).answer P v D e p t g l

theorem Seat.earlier {heavy : I → Prop} (p : Seat v₀ j y z i k₀ A₀ B₀ C₀)
    (c : ∀ k, heavy k → ρ k₀ < ρ k → Foot K h f₀ A₀ k) :
    EarlierArm K h f₀ ρ heavy (A₀ ++ (B₀ ++ C₀)) k₀ :=
  ⟨fun _ _ _ e m u g v k t a => c k t a g (p.prior e m u v)⟩

end Sheet
end Symbol
end NR15.Root.Flag
