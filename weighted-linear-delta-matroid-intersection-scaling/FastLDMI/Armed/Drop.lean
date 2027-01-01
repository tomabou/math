import FastLDMI.Armed.Rule

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {G H : Charge V K} {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}

theorem release_root (a : Rule C J t G) (g : i ∈ sons C x.m) :
    total G (part C x.m i) (release x) ≤ tally G (part C x.m i) i (x.nodes i) := by
  have p (j) (b : j ∈ part C x.m i) : below x j = packet (x.nodes i) := by
    rw [below,(mem_part.mp b).2]
  by_cases u : packet (x.nodes i) = none
  · have s (j) (b : j ∈ part C x.m i) : (release x).m j = i := by
      simp only [release,scatter,p j b,u,(mem_part.mp b).2]
    rw [single G (childAt g) s]
    simp only [release,recover,p i (childAt g),u,le_refl]
  cases d : x.nodes i with
  | point | pair => rw [d] at u; exact (u rfl).elim
  | fork l f b c =>
    have y : l = 0 := by by_contra k; apply u; simp [d,packet,k]
    have z : total G (part C x.m i) (release x) = total G (part C x.m i) ⟨b,c⟩ := by
      apply congr_total
      · intro j k
        simp [release,scatter,p j k,d,packet,y]
      intro j k
      simp [release,recover,p j (mem_sons.mp k).1,d,packet,y]
    rw [z,tally]
    exact le_add_of_nonneg_left (a.lower _ (smaller ..) i f)

theorem release_le (a : Rule C J t G) (s : Sane C x.m) (b : Pending P x L) :
    total G C (release x) ≤ total G C x := by
  have g : ∀ i ∈ C, ∀ j ∈ C, (release x).m i = (release x).m j → x.m i = x.m j := by
    intro i _ j _ w
    exact (b.same i).symm.trans ((congrArg _ w).trans (b.same j))
  rw [regroup G s g]
  exact sum_le_sum fun i k => release_root a k

theorem unchanged (a : Arbor.Change P x L d u) (g : i ∈ sons C (rename x d))
    (w : ¬Many x d i ∨ d.mode i ≠ .full) (G : Charge V K) :
    total G (part C (rename x d) i) x =
      tally G (part C (rename x d) i) i (x.nodes i) := by
  obtain ⟨_,p⟩ := a.old_region (mem_sons.mp g).2 w
  exact single G (childAt g) fun j e => (congrFun p j).mpr (mem_part.mp e).2

theorem layer_point [DecidableEq K] (v : Rule C J t G) (a : Arbor.Change P x L d u)
    (m : V → V) (g : i ∈ sons C (rename x d)) :
    tally G (part C (rename x d) i) i (Grove.node C m x d u i) ≤
      total G (part C (rename x d) i) x + extra J t (part C (rename x d) i) := by
  have z := extra_nonneg J t (part C (rename x d) i)
  cases b : d.mode i with
  | off =>
    rw [unchanged a g (.inr (by rw [b]; decide)),Grove.node,b]
    exact le_add_of_nonneg_right z
  | pin =>
    rw [unchanged a g (.inr (by rw [b]; decide)),Grove.node,b]
    exact (shorten ..).le.trans (le_add_of_nonneg_right z)
  | full =>
    rw [Grove.node,b]; dsimp only
    split
    · rw [tally,add_comm]
      exact add_le_add_right (v.upper _ (smaller ..) _ _) _
    rw [unchanged a g (.inl (by assumption))]
    exact prolong v (smaller ..) .. 


end
end FastLDMI.Armed
