import FastLDMI.Glen.Plan

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Glen
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}


theorem remark {s₀ : V → Prop} (w : Marked P D s₀ h q L τ)
    (a : ∀ i, s₀ i → (i ∈ D ↔ i ∈ J)) : Marked P J s₀ h q L τ := by
  induction w with
  | point => exact .point
  | pair => exact .pair
  | fork u hit kids ih =>
    refine .fork u ?_ (fun i b => ih i b (fun j d => a j d.1))
    rintro ⟨i,d,c⟩ U _ _ e s
    have k : Tier.Sectional.pull e J = Tier.Sectional.pull e D := by
      ext j
      simp only [Tier.Sectional.mem_pull]
      exact (a _ (s.mem j)).symm
    rw [k]
    exact hit ⟨i,(a i c).mpr d,c⟩ s

namespace Old
variable (w : Old M R P Q D C h q L τ)
include w

theorem localScope :
    Scope (Fintype.card V+1) (4*(C ∩ D).card) P Q C (C ∩ D) h q L τ := by
  refine {w.scope with closed := ?_,fixed := ?_}
  · intro i p
    have u : P.mate i ∈ C := w.scope.forest.toSurface.mate p
    simp only [mem_inter,u,p,true_and,w.scope.closed i p]
  intro i p d
  exact w.scope.fixed i p (fun a => d (mem_inter.mpr ⟨p,a⟩))

theorem brief (k : (C ∩ D).card^4 ≤ C.card) (n : (C ∩ D).Nonempty) :
    Given (Fintype.card V+1) 4 P Q C (C ∩ D) h (tree h q τ) L := by
  have p := w.localScope
  refine ⟨p.forest,tree_normal p.clipped,p.root,fun _ _ => rfl,p.ordinary,p.bound,p.raise,
    p.parity,n,inter_subset_left,p.closed,p.fixed,by simpa [extra] using p.limit,?_⟩
  rcases w.marked with a|a
  · exact remark a (fun i b => ⟨fun d => mem_inter.mpr ⟨b,d⟩,fun d => (mem_inter.mp d).2⟩)
  rw [inter_eq_left.mpr a] at k
  exact ((pow_lt_pow_right₀ w.pair (show 1 < 4 by decide)) |>.not_ge
    (by simpa using k)).elim

omit w in
theorem kid (u : Old M R P Q D C h q L (.fork l f x.toBed x.nodes))
    (t : M < C.card) (g : Branch P (inside C) h q L l f x.toBed B)
    (s : Forest P (inside C) x B) (b : i ∈ sons C x.m) :
    Old M R P Q D (part C x.m i) i x.q B (x.nodes i) := by
  have y := u.scope.kid g s.stored b
  have e := smaller C x.m i
  have a : ∀ j ∈ part C x.m i, Q.pay j - P.pay j ≤ 4 := fun j d => u.limited j (e d)
  exact ⟨{y with limit := extra_le a y.fixed},a,
    u.marked.imp (fun z => Armed.kid_marked z g b) (fun z => e.trans z),
    (Balance.before g.low).limit (Balance.below g t u.cap) b⟩

end Old


end
end FastLDMI.Glen
