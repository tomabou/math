import FastLDMI.Amber.Loss

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Amber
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



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}

variable {a₁ a₂ : ℤ}


namespace Road
variable (w₀ : Road M R P Q D E C h q L τ r I t)
include w₀

theorem paid : Paid M D C (tree h q τ) r I t := by
  induction w₀ with
  | stop w _ => exact (Paid.empty ..).prefix Subset.rfl _ _ _ _
  | down w p ih =>
    have a := w.keep (p.base.big.member w.branch.low rfl)
    exact (ih.keep p.last.2 a).prefix (p.last.2.trans (Small.smaller ..)) _ _ _ _

theorem suits : Suits M E.card (r.map snap) ∧ silence D (r.map snap) = 0 := by
  induction w₀ with
  | @stop C h q L l f x B w _ =>
    refine ⟨⟨?_,by simp⟩,?_⟩
    · intro u g
      rw [List.map_singleton,List.mem_singleton] at g
      exact g.symm ▸ (show M < (snap (stamp C h l f x.toBed)).scope.card ∧
        (snap (stamp C h l f x.toBed)).scope.card ≤ E.card from
          ⟨w.big.size,card_le_card w.sub⟩)
    simp [silence,mute,snap,stamp,w.big.hit]
  | down w p ih =>
    rw [List.map_cons]
    refine ⟨⟨?_,List.pairwise_cons.mpr ⟨?_,ih.1.2⟩⟩,?_⟩
    · intro u g
      rcases List.mem_cons.mp g with rfl|g
      · exact ⟨w.big.size,card_le_card w.sub⟩
      exact ih.1.1 u g
    · intro u g
      obtain ⟨o,e,rfl⟩ := List.mem_map.mp g
      exact (p.inside o e).1.trans (Small.smaller ..)
    simp [silence,mute,snap,stamp,w.big.hit,ih.2]

theorem panel :
    Panel M E.card D C I (Small.tree h q τ) (r.map snap) t := by
  obtain ⟨F,p,b⟩ := w₀.paid
  have u := w₀.suits
  refine ⟨by have := w₀.last.1.wide;omega,u.1,F,?_,by rw [u.2];simpa using b⟩
  intro i g
  rw [p i g]
  obtain ⟨o,tail,e,_⟩ := w₀.shape
  rw [e]
  rfl

theorem warm (a : E.card ≤ M^3) (b : 6 ≤ R) (d : 0 < M) :
    Ridge.Stack E r q (heat (r.map snap)) ∧
      ∀ p, heat (r.map snap) p ≤ R + (2*t/(M^3)) := by
  have e := w₀.base.big.size.trans_le (card_le_card w₀.base.sub)
  refine ⟨by simpa using w₀.reach q 0 (by simp),?_⟩
  intro p
  have := Nat.le_div_iff_mul_le (pow_pos d 3) |>.mpr
    (by rw [mul_comm];exact w₀.panel.enough a (d.trans e) p :
      (heat (r.map snap) p - 6)*M^3 ≤ 2*t)
  omega
end Road


end
end FastLDMI.Amber
