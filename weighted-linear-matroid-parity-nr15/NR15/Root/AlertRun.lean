import NR15.Root.Alarms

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

def SweepTicks (a : Alarm F) (f : Vault) (u₀ : Plot F)
    (g : Vault) (u₁ : Plot F) (L : Log F) (S : Finset ℕ) (n : ℕ) :=
  Ticks a (f,u₀) (g,u₁) n (L.length+1) ∧ More u₀ u₁ (raises S L)

theorem sweep_ticks (p : Search X D σ h α z δ k Z pred)
    (r : X ⊆ N) (q : Room N X D Z u h α f c)
    (a : Alert (ring h σ δ k z voice) Z pred out S)
    (s : Sweep F pred out Z Z' L) (u₀ : Plot F) :
    ∃ g u₁ n b, SweepTicks (ring h σ δ k z voice) f u₀ g u₁ L S n ∧
      Room N X D Z' u h α g b ∧
      n + charge h b ≤ 2 * rate h σ * (L.length + 1) + charge h c := by
  induction s generalizing f c u₀ with
  | stop o =>
    obtain ⟨g,i,t,b,w,w',m,e⟩ := p.probe q r
    have d := m.none o
    have x := tick_run (a₃:=ring h σ δ k z voice) w u₀
    rw [d,pulse,ite_eq_left rfl] at x
    exact ⟨g,u₀,t,b,⟨.single rfl x,.nil _⟩,w',by simpa using e⟩

  | @fire Z Z' i L m hit top _ ih =>
    obtain ⟨g,j,t,b,w,w',s,e⟩ := p.probe q r
    have d := s.first m hit top
    subst j
    have y : i ≠ 0 := fun v => p.frame.no true (v ▸ p.live m)
    have x := tick_run (a₃:=ring h σ δ k z voice) w u₀
    rw [pulse,ite_eq_right y] at x
    obtain ⟨g',u',t',b',⟨v,l⟩,r',e'⟩ := ih (p.restrict (erase_subset ..)) (w'.kill i)
      (fun _ m => a _ (mem_of_mem_erase m)) (record u₀ (direct F i) (select (ring h σ δ k z voice) i))
    refine ⟨g',u',t+t',b',⟨.more rfl x v,More.cons _ (a _ m hit) l⟩,r',?_⟩
    rw [List.length_cons,mul_add _ (_+1) 1,mul_one]
    omega

theorem sweep (p : Search X D σ h α z δ k Z pred)
    (r : X ⊆ N) (q : Room N X D Z u h α f c)
    (a : Alert (ring h σ δ k z voice) Z pred out S)
    (s : Sweep F pred out Z Z' L) (u₀ : Plot F)
    (v : Z.card ≤ n) :
    ∃ g u₁ m b, (alarm F).Runs ((ring h σ δ k z voice,(f,u₀),true),n+1) (g,u₁) m ∧
      More u₀ u₁ (raises S L) ∧ Room N X D Z' u h α g b ∧
      m + charge h b ≤ 3 * rate h σ * (L.length + 1) + charge h c := by
  obtain ⟨g,u₁,t,b,⟨w,o⟩,r',e⟩ := sweep_ticks p r q a s u₀
  refine ⟨g,u₁,t+1,b,
    ⟨(_,(g,u₁),false),⟨rfl,_,_,w,by have := s.card; omega,le_rfl⟩,⟨rfl,Nat.succ_pos _⟩⟩,
    o,r',?_⟩
  nlinarith [rate_pos h σ]

end NR15.Root.Index
