import NR15.Root.Duty

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

variable {z : Twins F} {pred : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {voice : Voice F} {u₀ u₁ u₂ : Plot F}

variable {stack : Stack} {cmd : Op}

variable {c₀ c₁ c₂ : Core F} {b₀' b₁ b₂ : ℕ}

variable {a₁ a₂ m m₁ m₂ d₀ d₁ d₂ b₃ : ℕ} {book₀ book₁ : DNS.Book} {u₃ : Plot F}

variable {mask : Mem Bool} {v₀ : ℕ}

open NR15.Root.Flag
variable {J J₁ J₂ : Net.Plan}

variable {a₀' a₁' a₂' : Archive F} {history : Mem Receipt} {order : Mem (ℕ × ℕ)}

def Cooled (σ : Schema) (x : Sheet F) (i : ℕ) :=
  i ∈ x.named → x.link i < width σ

def Eligible (X D : Finset ℕ) (σ : Schema) (x : Sheet F) (i : ℕ) :=
  i < x.free ∧ (i ∈ x.named → Hot X D σ (x.cols i) ∧
    (x.link i < width σ ∨ x.link i = i ∧ ceiling X ≤ i))

def Lineup (X D : Finset ℕ) (σ : Schema) (x : Sheet F) (J : Net.Plan) :=
  ∀ r ∈ J, (Cooled σ x r.1 ∧ Eligible X D σ x r.1) ∧ Eligible X D σ x r.2

theorem Eligible.warm (a : Eligible X D σ x i) (g : Good X x)
    (b : Stocked X D σ h α x r₀) : Warm X D σ x i := by
  intro m
  refine ⟨(a.2 m).1,?_⟩
  rcases (a.2 m).2 with l|⟨l,_⟩
  · exact b.first _ (g.2.mem _ m) l
  rw [l]
  exact (a.2 m).1

theorem next_link (g : Good X x) (d : Good X x₁) (z : Extends x x₁)
    (m : i ∈ x.named) : x₁.link i ≤ x.link i := by
  have q := (g.2.leaders_iff.mp (g.2.self_mem m)).2
  rw [← z.merge _ _ q]
  exact d.all _

theorem Cooled.after (a : Cooled σ x k) (g : Good X x) (d : Good X x₁)
    (z : Grows X x x₁) (p : k < x.free) : Cooled σ x₁ k := by
  intro t
  have m := ((z.count _).mp t).resolve_right (fun y => p.not_ge y.1)
  exact (next_link g d z.ext m).trans_lt (a m)

theorem protected_step (t : Test X D x i j x₁ L) (g : Good X x) (m : k ∈ x.named)
    (p : x.link k = k) (a : ceiling X ≤ k)
    (l : Cooled σ x i ∨ Cooled σ x j) :
    x₁.link k < width σ ∨ x₁.link k = k := by
  induction t with
  | swap _ ih => exact ih l.symm
  | @call i j y L m₁ m₂ u c d =>
    obtain ⟨r,e⟩ := c.endAt g
    have f : y.link i < width σ := l.elim
      (fun h => (next_link g r c.ext m₁).trans_lt (h m₁))
      (fun h => e.symm ▸ (next_link g r c.ext m₂).trans_lt (h m₂))
    by_cases h : x.link k = x.link i
    · exact Or.inl ((c.ext.merge _ _ h).trans_lt f)
    by_cases v : x.link k = x.link j
    · exact Or.inl ((c.ext.merge _ _ v).trans_lt (e.symm.trans_lt f))
    rw [p] at h v
    exact Or.inr (c.stop _ m p a h v)
  | same | fired | removed | only => exact Or.inr p

end NR15.Root.Index
