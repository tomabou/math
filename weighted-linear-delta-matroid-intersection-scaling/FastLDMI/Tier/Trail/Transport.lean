import FastLDMI.Tier.Trail.Change

/-! # The nonscalar response criterion is independent of the local enumeration -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trail
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}


variable {C : Finset V} {c : V → Prop} {w : V → ℤ} {m : V → V}
    {u u' : Store V K} {j₀ : Twig V K} {x₀ : Bed V K}


variable {σ : Rewrite.Selection V K}
    {a₀ : Axis V} {T₀ : Finset (Fin m₀)} {X : Stream.Square K m₀ a}
    {v₀ : Reform.Archive K a m₀} {R₀ : Matrix (Fin a) (Fin m₀) K}

open Rewrite Track



theorem opened (k : T.Good h) (v : FullPrice T D) :
    ∃ J, J.Nonempty ∧ Shows (T.state D) J ∧ score T.q J = T.cap D := by
  obtain ⟨d,P,p,n⟩ := v
  obtain ⟨u,e⟩ := k.full.lines _ ⟨D,d,p⟩
  obtain ⟨i,r,a⟩ := n.arm p.plane e
  exact ⟨_,⟨i,by simp [pattern_eq r]⟩,(Polar.Layer.test p _).mp (pattern_show p.plane e a)⟩

theorem sufficient (k : T.Safe) (v : T.legal D)
    (n : J.Nonempty) (t : Shows (T.state D) J) (e : score T.q J = T.cap D) :
    FullPrice T D := by
  have x : Peak (T.state D) T.q J := ⟨t,e.symm ▸ k.bound D v⟩
  have a := x.layer (k.plane D)
  rw [e] at a
  obtain ⟨i,b⟩ := n
  obtain ⟨_,g,u⟩ := shows_nonzero ((a.test J).mpr ⟨t,e⟩) b
  exact ⟨v,_,a,Armed.of_pos g u⟩

theorem cast (η : W ≃ V) {S : Polar.Table W K}
    (a : T.Good h) (b : S.Safe) (u : FullPrice T D)
    (m : S.map = block η T.map) (t : S.q = T.q ∘ η)
    (l : S.legal (pull η D)) (c : S.cap (pull η D) = T.cap D) :
    FullPrice S (pull η D) := by
  obtain ⟨J,⟨i,r⟩,s,e⟩ := opened a u
  apply sufficient b l (J:=pull η J)
  · exact ⟨η.symm i, by simp [r]⟩
  · rw [Polar.Table.state,m,shows_cast]
    exact s
  rw [t,score_cast,c,e]

end
end FastLDMI.Tier.Trail
