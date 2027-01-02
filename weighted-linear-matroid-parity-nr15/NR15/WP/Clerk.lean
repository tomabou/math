import NR15.WP.Credit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}

def maxDelay (p : Source.Params) := Source.load p / p.1.2 + 1

def Issued (m : Caps) (x : Head F) := name x ∈ m (kind x)

theorem Source.compare (g : DP.Open R V A) (u : Source.Valid R V γ conf.2)
    (s : Desk n conf root L p r₀) (v : Source.Leaf p γ x₁ a) (w : Source.Leaf p γ x₂ b)
    (i : name x₁ < n) (j : name x₂ < n) (B : ℕ) :
    (∃ q r₁ k,
      transducer F conf B ((),false,r₀) [probe (x₁,x₂)] ((),false,r₁) k ∧
      Desk n conf root L q r₁ ∧ p.Weld q (name x₁) (name x₂) ∧
      ∀ U : Caps, Issued U x₁ → Issued U x₂ → assets conf q U + k ≤ assets conf p U) ∨
    (∃ r₁ k, transducer F conf B ((),false,r₀) [probe (x₁,x₂)] ((),true,r₁) k ∧
      Hit n conf root L p r₁ a b ∧ k ≤ maxDelay conf) := by
  by_cases e : p.key (name x₁) = p.key (name x₂)
  · refine .inl ⟨p,r₀,0,Source.skip s e,s,
      ⟨.refl _,e,fun l m => ?_,fun _ _ => rfl⟩,fun _ _ _ => le_rfl⟩
    unfold Atlas.touches;rw [e];grind
  by_cases h : (Source.test conf.2 (x₁,x₂)).2 = 0
  · obtain ⟨t,c⟩ := Source.test_failed g u v w h
    obtain ⟨q,d,r⟩ := s.clean.join i j g w.live t w.root
    refine .inl ⟨q,_,_,Source.merged s e h,⟨s.num,r,s.book⟩,d,?_⟩
    intro U l m
    unfold Issued at l m
    rw [c] at l
    have z := assets_pay d.1 l m e d.2.1 conf
    simpa only [waitTime,Source.charge,c,max_self,delayFee] using z
  refine .inr ⟨_,_,Source.achieved s e h,⟨[],?_,Source.test_won g u v w h⟩,
    waitTime_le _ _⟩
  rw [List.append_nil]
  exact ⟨s.num,s.clean,s.book⟩

end NR15.WP
