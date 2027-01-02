import NR15.Root.Masked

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

variable (h₀ : Appeal X x i j P Q)
include h₀

variable (s : Loud X x.cols (lo x j) (residue X x i j r) k x.live Z L)
  (p₁ : Call X (x.loan i j k r Z) k x.free k y M)
  (v : Single X (x.loan i j k r Z) k x.free y M)
include s p₁ v

omit p₁ in
theorem Appeal.loan_primary {A B : Log F} (e₀ : M = A ++ e :: B)
    (u : Grows X (x.loan i j k r Z) y)
    (t : Listens x y θ) (q : Alone x (x.link i) θ)
    (d : ∀ θ, Listens (x.loan i j k r Z) y θ → Alone (x.loan i j k r Z) x.free θ →
      Stops θ A ∧ route θ e.1 = θ x.free ∧ Stops θ B)
    (l : Listens x (x.loan i j k r Z) θ) :
    Stops θ A ∧ route θ e.1 = θ (x.link i) ∧ Stops θ B := by
  have b := h₀.loan_ok s
  have a := h₀.loan_ext s
  obtain ⟨m,p,o,_⟩ := h₀.loan_start s
  obtain ⟨_,_,_,_,g⟩ := s.log
  have f : (x.loan i j k r Z).link x.free = x.free := h₀.good.1.untouched _ h₀.good.1.new
  have d' : ∀ w, Listens (x.loan i j k r Z) y w →
      Alone (x.loan i j k r Z) ((x.loan i j k r Z).link x.free) w →
      Stops w A ∧ route w e.1 = w ((x.loan i j k r Z).link x.free) ∧ Stops w B := by
    rwa [f]
  have t₀ := v.1.2
  rw [e₀] at t₀
  have r₀ : (x.loan i j k r Z).lead = insert x.free x.lead :=
    (h₀.good.shrink g.sub).1.draft_lead ..
  have o₁ : k < x.free := h₀.good.1.early _ m
  have o₂ := p.trans h₀.order
  have y₁ (l) (n : l ∈ (x.loan i j k r Z).lead) (t : l < k) : θ l = 0 := by
    rw [r₀] at n
    exact q.solo _ ((mem_insert.mp n).resolve_left (t.trans o₁).ne) (t.trans o₂).ne
  have y₂ : θ ((x.loan i j k r Z).link k) = 0 :=
    q.solo _ (h₀.good.2.self_mem m) ((h₀.good.all _).trans_lt o₂).ne
  have r := t₀.project u b (h₀.loan_early s) (t.suffix a) (fun _ m => q.dedicated _ (g.sub m))
    y₁ y₂ (b.2.self_mem (a.sub m)) (b.2.self_mem (mem_insert_self ..)) d'
  rwa [f,h₀.loan_route s l,q.solo _ h₀.leader₂ h₀.order.ne,mul_zero,sub_zero] at r

variable (p₂ : Call X y (x.link j) x.free k z H₀) (w : Single X y (x.link j) x.free z H₀)
include p₂ w

theorem Appeal.loan_later (u : Alone x (x.link i) θ) (t : Listens x z θ) :
    Stops θ H₀ := by
  obtain ⟨_,_,_,_,g⟩ := s.log
  obtain ⟨d,f,e,j₂⟩ := h₀.loan_next s p₁
  have a := h₀.loan_loss s v.1.1
  have l := (h₀.before s).trans h₀.order
  have e' : Earlier X y (x.link j) x.free k := by
    rw [Earlier.of_lt (by rw [f]; exact e.trans_lt (h₀.before s)),f]
    exact j₂
  have y₁ : θ (y.link (x.link j)) = 0 := by
    rw [f]; exact u.solo _ h₀.leader₂ h₀.order.ne
  have y₂ : θ (y.link x.free) = 0 :=
    u.solo _ (a (d.2.self_mem (p₁.ext.sub (mem_insert_self ..)))) (e.trans_lt l).ne
  exact w.1.2 k e' θ ⟨fun _ m => u.dedicated _ (g.sub (p₁.ext.live m)),
    fun _ m q => u.solo _ (a m) (q.trans l).ne,y₁,y₂⟩
      (t.suffix ((h₀.loan_ext s).trans p₁.ext))

end Sheet
end Symbol
end NR15.Root.Flag
