import NR15.Tier.YrEcho
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {Δ : Set I}
open scoped Classical
variable {σ : Session F I}

open NR15.Tier.Track

theorem Kept.applyCheck {a b : Check F I} (t : Kept a r o α π p s P₀ A₀)
    (z : ∀ o L π p s l j v G, a o L π p s l j v G → b o L π p s l j v G) :
    Kept b r o α π p s P₀ A₀ := by
  induction t with
  | void => exact .void
  | pair n v y => exact .pair n v y
  | merge _ _ d i j => exact .merge i j d
  | raise _ a b c d f g h i j k u => exact .raise u a b c d f g h i j (z _ _ _ _ _ _ _ _ _ k)
  | adjust _ a b c => exact .adjust c a b

end Spin
end NR53.Wedge
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {σ : Session F I}
open scoped Classical

open NR15.Tier.Track

theorem Kept.applyCheck {a b : Check F I} (t : Kept a r o c ρ π p s P₀ A₀)
    (z : ∀ o L π p s l j v G, a o L π p s l j v G → b o L π p s l j v G) :
    Kept b r o c ρ π p s P₀ A₀ := by
  induction t with
  | real h => exact .real (h.applyCheck z)
  | cut d e f g h => exact .cut d e f g h
  | merge _ _ d i j => exact .merge i j d
  | raise _ a b c d f g h i j k u => exact .raise u a b c d f g h i j (z _ _ _ _ _ _ _ _ _ k)
  | adjust _ a b c => exact .adjust c a b

theorem Taped.exchangedEcho {c₁ : Upper I} (c : Taped (Echoing Δ (ReadyAt σ Δ)) r 0 c₁ ρ π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (leg : Legal p s A) (m : W.Nodup) (u : ∀ i ∈ W, i ∉ c₁.zone)
    (h₀ : P₀ w b x y) (a : w+weight p W = 0)
    (v : vac (A.C (term F W.reverse * x)) ≠ 0) (ch : Chose Δ c₁.zone A₀ x)
    (start : σ.Start Δ 0 c₁.zone π) :
    ∃ ρ' Z q P₁ A₁ H, Exchange c₁ ρ ρ' π p s P₀ A₀ A w b x Z W q P₁ A₁ H ∧
      Taped (EchoingZero Δ (WrittenAt σ)) true 0 c₁ ρ' (twist (Z++W) π) (twist W q) (twist (Z++W) s) P₁ A₁ ∧
      σ.Balanced 0 c₁.nodes c₁.zone q ∧ σ.Shows c₁.nodes A₁ := by
  have d := (root_tight (c.built.good.sound.bound h₀).1 leg a v).1
  have pre : Prior σ 0 c₁.zone (.refl _ _) :=
    ⟨fun z => ⟨z,fun _ => rfl⟩,⟨∅,confined_id _ _,Set.empty_disjoint _⟩,σ.first⟩
  obtain ⟨ρ',Z,q,P₁,A₁,B,E,X,f,tape,buf,showing⟩ := c.rewalk o h₀ d ch start pre
  obtain ⟨H,b⟩ := f.exchange c.built o leg m u h₀ a v
  rw [zero_add] at buf showing
  refine ⟨ρ',Z,q,P₁,A₁,H,b,.adjust tape (odd_twist _ o) ?_,buf,showing⟩
  intro i e
  have h : i ∉ W := fun l => u i l e
  exact ⟨twist_old h,by simp [twist,h],twist_old h,rfl⟩

set_option maxHeartbeats 900000 in
theorem Taped.reversedEcho (c₀ : Taped (Echoing Δ (ReadyAt σ Δ)) r 0 c ρ π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (g : c.uniform s) (leg : Legal p s A) (m : W.Nodup) (u : ∀ i ∈ W, i ∉ c.zone)
    (h₀ : P₀ w b x y) (a : w+weight p W = 0)
    (v : vac (A.C (term F W.reverse * x)) ≠ 0) (ch : Chose Δ c.zone A₀ x)
    (start : σ.Start Δ 0 c.zone π) :
    ∃ ρ' Z q P₁ A₁ C H, Installed σ c ρ ρ' π p s A₀ A w b x Z W q P₁ A₁ C H ∧
      Kept (EchoingWithin Δ c.hidden (WrittenAt σ)) true 0 c ρ' (twist (Z++W) π) q (twist (Z++W) s) P₁ A₁ := by
  obtain ⟨ρ',Z,q,R₀,C₀,K,h,tape,buf,sh⟩ := c₀.exchangedEcho o leg m u h₀ a v ch start
  obtain ⟨B,E,X,f,_⟩ := h.shifted
  have g' : c.uniform (twist (Z++W) s) := by
    apply (g.turn f.changes).congr
    intro i e
    simp [twist,show i ∉ W from fun l => u i l e]
  obtain ⟨P₁,A₁,C,H,d,r,e,corr,tape',sh'⟩ := tape.redisplay (odd_twist _ o) g' h.legal sh (Set.Subset.refl _)
  refine ⟨ρ',Z,twist W q,P₁,A₁,C,H,?_,tape'⟩
  refine ⟨⟨d,r,f.changes,f.link.subset,fun {_} k => f.mask k,?_,
    f.price,f.balance,g',f.total m u a,h.nodup,h.regular,?_,?_⟩,tape'.applyCheck (fun _ _ _ _ _ _ _ _ _ e => e.1),sh',⟨?_,buf.away⟩,?_⟩
  · have p := f.link.raw f.step
    rw [inverse,from_empty (List.nodup_reverse.mpr f.link.nodup)] at p
    exact p.symm
  · rw [← e]
    exact h.pivoted
  · intro z
    rw [corr,h.value]
  · intro i e
    simp [twist,show i ∉ W from fun a => u i a e,buf.prices i e]
  · intro i e
    simp [twist,f.zone i e]
end Upper
end NR53.Wedge.Spin.Deferred
