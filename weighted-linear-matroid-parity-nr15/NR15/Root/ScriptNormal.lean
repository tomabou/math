import NR15.Root.Enact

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

variable {f g : I → F} {ρ : I → ℕ}
  {W₀ : Stages I F} {A₀ : Block I F} {a₀ a₁ : Sequence I F}
  {v₀ : Note I F}

def predict (a : I → F) : Sequence I F → Option (Finset I)
  | [] => none
  | v::w => if a ⬝ᵥ v.1 = 0 then predict a w else some v.2

theorem predict_none (m : Lost g a₀) : predict g a₀ = none := by
  induction a₀ with
  | nil => rfl
  | cons v w ih =>
    rw [predict,if_pos (m _ List.mem_cons_self)]
    exact ih fun _ p => m _ (.tail _ p)

theorem predict_some (m : Lost g a₀) (n : g ⬝ᵥ v₀.1 ≠ 0) :
    predict g (a₀ ++ v₀::a₁) = some v₀.2 := by
  induction a₀ with
  | nil => simp [predict,n]
  | cons v w ih =>
    rw [List.cons_append,predict,if_pos (m _ List.mem_cons_self)]
    exact ih fun _ p => m _ (.tail _ p)

def Reports (f : I → F) (C : Block I F) (w : Sequence I F) :=
  ∀ g, Net.Answer (test f g) C (predict g w)

theorem Reports.found (p : Reports f A₀ a₀) {B : Sequence I F} (e : a₀ = a₁ ++ v₀ :: B)
    (m : Lost g a₁) (n : g ⬝ᵥ v₀.1 ≠ 0) : Net.Answer (test f g) A₀ (some v₀.2) := by
  have t := p g
  rwa [e,predict_some m n] at t

theorem Reports.normal (p : Reports f A₀ a₀) (s : DNS.Spine.Stars K h)
    (r : Readout K h ρ f univ A₀) : Normal K h univ f ρ a₀ := by
  refine ⟨?_,?_,?_⟩
  · intro g m X w
    have t := p g
    rw [predict_none m] at t
    obtain ⟨a,b⟩ := w.hit
    exact r.skip _ t _ a.2.1 (by rw [inter_univ]; exact a.2.2) b
  · intro P v B e g m n
    obtain ⟨H,w,t,q⟩ := p.found e m n
    rw [← q]
    obtain ⟨a,b,c,_⟩ := r.win _ _ _ t
    exact (won_iff s).mpr ⟨⟨subset_univ _,a,b⟩,c⟩
  intro P v B e g m n T t w
  obtain ⟨H,u,d,q⟩ := p.found e m n
  rw [← q] at t ⊢
  exact ((r.win _ _ _ d).2.2.2 _ w.hit.1.2.1 t w.hit.2).symm

def sequence (x y : Sheet F) (v : ℕ → I → F) (η : ℕ → Finset I) (L : Log F) :=
  L.map fun u => (route (compute x y v) u.1,Net.support η u.2)

theorem predicted (x y : Sheet F) (v : ℕ → I → F) (a : I → F) (η : ℕ → Finset I)
    (L : Log F) :
    predict a (sequence x y v η L) =
      (award (assigned x y v a) L).map (Net.support η) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [award_step,assigned_one]
    unfold sequence at *
    rw [List.map_cons,predict]
    simp only
    split <;> simp_all

structure Prepared (K : Matrix I I F) (f : I → F) (W : Stages I F)
    (x : Sheet F) (R V X D : Finset ℕ) (v : ℕ → I → F)
    (η : ℕ → Finset I) (J : Net.Plan) : Prop where
  issued : Issued X D x
  named : Named x D J
  native : Native x v
  backdrop : Backdrop R V X D x.named x.cols
  fst : η 0 = ∅
  snd : η 1 = ∅
  plan : ∀ g : I → F, ∃ d : ℕ → I → F, d 0 = f ∧ d 1 = g ∧
    Net.Schedule K V (input x v g) d η R {0,1} J W

variable {v : ℕ → I → F}
theorem Prepared.reports (p : Prepared K f W₀ x R V X D v η J)
    (s : Script X D x J y L) : Reports f (tables K W₀) (sequence x y v η L) := by
  intro a
  rw [predicted]
  obtain ⟨d,t,u,b⟩ := p.plan a
  have dag : Triangle R V (input x v a) := by
    intro i m l q e
    unfold input
    rw [Function.update_of_ne ((p.backdrop.past _ m).trans_le e).ne']
    exact p.backdrop.dag _ m _ q e
  have z := b.run dag p.backdrop.zero p.backdrop.one p.fst p.snd
    (s.actual_run p.issued p.backdrop p.named v a p.native)
  rwa [t,u] at z

theorem Prepared.normal (p : Prepared K f W₀ x R V X D v η J)
    (s : Script X D x J y L) (w : DNS.Spine.Stars K h)
    (e : Placement K h ρ univ W₀) (m : Saturated K h f) :
    Normal K h univ f ρ (sequence x y v η L) :=
  (p.reports s).normal w (e.readout w (Front.initial ..) (empty_union _) m)

end Sheet
end Symbol
end NR15.Root.Flag
