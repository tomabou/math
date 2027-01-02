import NR15.Root.Course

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

def Dead (x : Sheet F) (θ : ℕ → F) :=
  (∀ i ∈ x.lead, θ i = 0) ∧ (∀ i ∈ x.live, θ i = 0)

theorem Test.dead (u : Test X D x i j y L) (g : Good X x)
    (t : Dead x θ) (q : Listens x y θ) : Stops θ L := by
  induction u with
  | swap _ ih => exact ih q
  | @call i j y L a b _ _ w =>
    exact w.1.1.2 (ceiling X) (Earlier.both (before_limit _ _ _ _) (before_limit _ _ _ _))
      θ ⟨t.2,fun _ h _ => t.1 _ h,t.1 _ (g.2.self_mem a),t.1 _ (g.2.self_mem b)⟩ q
  | fired _ h _ _ => simp [Stops,Sheet.fired,direct,route,t.2 _ h]
  | same | removed | only => simp [Stops]

theorem Course.dead (u : Course X D x J y L) (t : Dead x θ)
    (q : Listens x y θ) : Stops θ L := by
  induction u with
  | endAt => simp [Stops]
  | step g b v d ih =>
    have a := (v.test.feed g).ext
    have w := v.test.dead g t (q.prefix d.ext)
    exact (w.raise _).add (ih ⟨fun _ m => t.1 _ (v.test.lead m),
      fun _ m => t.2 _ (a.live m)⟩ (q.suffix a))

theorem Test.gone (p : Test X D x i j y L) (a : j ∈ x.live)
    (d : i ∉ D) (n : j ∈ D) (u : j ∉ x.named) :
    j ∉ y.live ∧ ∃ P, L = Sheet.fired F j P := by
  suffices ∀ i j y L, Test X D x i j y L →
      ((j ∈ x.live → i ∉ D → j ∈ D → j ∉ x.named →
          j ∉ y.live ∧ ∃ P, L = Sheet.fired F j P) ∧
       (i ∈ x.live → j ∉ D → i ∈ D → i ∉ x.named →
          i ∉ y.live ∧ ∃ P, L = Sheet.fired F i P)) from
    (this _ _ _ _ p).1 a d n u
  intro i j y L q
  induction q with
  | swap _ ih => exact ih.symm
  | same m v _ | call m v _ _ _ =>
    exact ⟨fun _ _ _ w => False.elim (w v),fun _ _ _ w => False.elim (w m)⟩
  | fired m _ _ _ =>
    exact ⟨fun _ w => False.elim (w m),fun _ _ _ _ => ⟨notMem_erase _ _,_,rfl⟩⟩
  | removed m q =>
    exact ⟨fun _ w => False.elim (w m),fun h => False.elim (q h)⟩
  | only m v =>
    exact ⟨fun _ w => False.elim (w m),fun _ w => False.elim (w v)⟩

theorem Separate.quiet (u : Separate k L) (z : ∀ i, i ≠ k → θ i = 0) :
    Stops θ L := by
  intro e m
  obtain ⟨a,b⟩ := u _ m
  simp [route,z _ a,z _ b]

theorem Grows.compute_mute (s : Grows X x y) (g : Good X x) (m : k ∉ y.named)
    (p : ∀ i, i ≠ k → θ i = 0) :
    ∀ i, i ≠ k → compute x y θ i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro q
    by_cases h : x.free ≤ i ∧ i < y.free
    · have e := (s.count _).mpr (.inr h)
      have t : (y.expression i).1 < i ∧ (y.expression i).2.1 < i → compute x y θ i = 0 := by
        intro l
        rw [compute_new h.1 h.2 l]
        have a := ih _ l.1
        have b := ih _ l.2
        have z : i ∉ x.named := fun u => h.1.not_gt (g.1.early _ u)
        have r := (s.new i e z).source.refs
        simp [route,a (fun v => m (v ▸ r.1)),b (fun v => m (v ▸ r.2))]
      exact t (s.new i e (fun u => h.1.not_gt (g.1.early _ u))).early
    rw [compute,dif_neg (fun u => h ⟨u.1,u.2.1⟩)]
    exact p _ q

end Sheet
end Symbol
end NR15.Root.Flag
