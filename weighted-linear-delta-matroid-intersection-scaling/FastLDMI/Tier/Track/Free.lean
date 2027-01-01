import FastLDMI.Tier.Track.Compare

/-! # An unsealed child has the exact vertical response on empty input -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o b o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}


variable {C : Finset V} {c : V → Prop} {w : V → ℤ} {m : V → V}
    {u u' : Store V K} {j₀ : Twig V K} {x₀ : Bed V K}

theorem zero_fee (v : Stored E Y c h q N j₀) (a : EmptyOn Y c)
    (s : Arbor.Span c ρ) :
    (E.tile ρ q N).fee ∅ = 0 := by
  simp [Book.tile,cost, v.unspent a _ (s.mem _)]

theorem zero (v : Stored E Y c h q N j₀) (a : EmptyOn Y c)
    (s : Arbor.Span c ρ) :
    (E.tile ρ q N).Exact ∅ (graph ∅ 0) := by
  obtain ⟨b,x⟩ := s.fill _ v.face.center
  have z := (projects_of_free ((v.free a).sub s))
  have g := v.face.good s b x
  have t := coord_layer ∅ (E.tile ρ q N).q (K:=K)
  rw [score_eq,show cost (E.tile ρ q N).q ∅ = 0 from sum_empty,← zero_fee v a s] at t
  exact Polar.Layer.change t (vertical_empty z g.iso).symm (Same.refl _)

theorem numbered (s : Arbor.Span (fun i => i ∈ C) ρ) (D : Finset V) :
    (pull ρ D).image ρ = D ∩ C := by
  ext i
  simp only [mem_image,mem_pull,mem_inter]
  constructor
  · rintro ⟨j,x,rfl⟩
    exact ⟨x,s.mem _⟩
  rintro ⟨x,b⟩
  obtain ⟨j,rfl⟩ := s.fill i b
  exact ⟨_,x,rfl⟩

theorem paid (s : Arbor.Span c ρ) (v : Stored E Y c h q N j₀)
    (e : EmptyOn Y c) (a : ∀ i, c i ↔ i ∈ C)
    (t : ∀ i, c i → E.pay i = w i) :
    (E.tile ρ q N).fee (pull ρ D) = cost w (D ∩ C) := by
  have u : (∑ i, E.offset (ρ i)) = 0 := sum_eq_zero (fun i _ => v.unspent e _ (s.mem i))
  have b : Arbor.Span (fun i => i ∈ C) ρ := by
    rw [show (fun i => i ∈ C) = c from funext fun i => propext (a i).symm]
    exact s
  change cost (E.pay ∘ ρ) (pull ρ D) - _ = _
  rw [u,sub_zero,← numbered b D,cost,cost,sum_image s.inj.injOn]
  exact sum_congr rfl fun i _ => t _ (s.mem _)

theorem strict_same {q : V → ℤ} {a b : ℤ} {G : Rep V K}
    (x : Polar.Layer P q a R) (y : Polar.Layer P q b G) :
    Same R G := by
  have u : a = b := by
    obtain ⟨_,v,t⟩ := x.achieved
    obtain ⟨_,w,e⟩ := y.achieved
    rw [←t,←e]
    exact le_antisymm (w.bound _ v.showAt) (v.bound _ w.showAt)
  subst b
  exact x.unique y

theorem Active.match {R Q : Rep V K} {p : ℤ}
    (z : T.Exact J P) (h : Polar.Layer R T.q p Q)
    (t : Same R (T.state J)) (x : Armed Q) :
    Active T J :=
  ⟨_,z,x.covary (strict_same (h.change t (.refl _)) z)⟩


end
end FastLDMI.Tier.Track
