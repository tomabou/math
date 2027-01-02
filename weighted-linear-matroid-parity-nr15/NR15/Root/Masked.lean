import NR15.Root.PrimaryStraight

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

theorem Grows.listens (h : Grows X x y) (w : ℕ → F) : Listens x y (compute x y w) := by
  intro i m d
  obtain ⟨a,b⟩ := ((h.count _).mp m).resolve_left d
  exact compute_new a b (h.new _ m d).early _

theorem route_sub (u v : ℕ → F) (t : Tag F) :
    route (u-v) t = route u t - route v t := by
  simp only [route,Pi.sub_apply,smul_eq_mul]
  ring

theorem Listens.sub {u v : ℕ → F} (a : Listens x y u) (b : Listens x y v) :
    Listens x y (u-v) := by
  intro i m d
  rw [route_sub,Pi.sub_apply,a i m d,b i m d]

theorem Stops.of_sub {u v : ℕ → F} (a : Stops (u-v) L) (b : Stops v L) :
    Stops u L := by
  intro e m
  have p := a e m
  rwa [route_sub,b _ m,sub_zero] at p

theorem Muted.project {u : ℕ → F} {A B : Log F}
    (p : Muted X x i j y (A ++ e :: B))
    (h : Grows X x y) (g : Good X x) (n : Earlier X x i j k)
    (l : Listens x y u) (d : ∀ t ∈ x.live, u t = 0)
    (q : ∀ t ∈ x.lead, t < k → u t = 0)
    (f : u (x.link i) = 0) (c₁ : x.link i ∈ x.lead)
    (c : x.link j ∈ x.lead)
    (r : ∀ w, Listens x y w → Alone x (x.link j) w →
      Stops w A ∧ route w e.1 = w (x.link j) ∧ Stops w B) :
    Stops u A ∧ route u e.1 = u (x.link j) ∧ Stops u B := by
  let z (t : ℕ) := if t = x.link j then 0 else u t
  let b := compute x y z
  have a (t) (m : t ∈ x.lead) : b t = z t :=
    compute_old (g.1.early _ (g.2.leaders_iff.mp m).1) _
  have b₀ (t) (m : t ∈ x.live) : b t = 0 := by
    rw [show b t = z t from compute_old (g.1.separate _ m).2.1 _]
    simp [z,d _ m]
  have b₁ : b (x.link j) = 0 := by rw [a _ c]; simp [z]
  have b₂ : b (x.link i) = 0 := by
    rw [a _ c₁]; simp [z,f]
  have b₃ : Quiet x i j k b := by
    refine ⟨b₀,?_,b₂,b₁⟩
    intro t m w; rw [a _ m]; simp [z,q _ m w]
  have b₄ : Alone x (x.link j) (u-b) := by
    refine ⟨fun t m => by rw [Pi.sub_apply,d _ m,b₀ _ m,sub_zero],?_⟩
    intro t m e; simp [a _ m,z,e]
  have l' : Listens x y b := h.listens z
  have s := p k n b b₃ l'
  obtain ⟨h₀,t₀,p₀⟩ := r _ (l.sub l') b₄
  rw [route_sub,s e (List.mem_append_right _ List.mem_cons_self),Pi.sub_apply,b₁,sub_zero,sub_zero] at t₀
  exact ⟨h₀.of_sub (fun _ t => s _ (List.mem_append_left _ t)),t₀,
    p₀.of_sub (fun _ t => s _ (List.mem_append_right _ (.tail _ t)))⟩

end Sheet
end Symbol
end NR15.Root.Flag
