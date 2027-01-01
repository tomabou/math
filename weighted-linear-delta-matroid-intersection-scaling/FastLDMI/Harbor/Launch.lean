import FastLDMI.Harbor.Link

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Harbor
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
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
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

variable {a₀ : Option V} {p₁ p₂ p₃ z₁ z₂ z₃ : ℕ}
open River
open Current
variable [DecidableEq K]


local notation "o₀" => (stamp C h l f (Store.toBed x))

theorem launch (o : Forest P (inside C) x B) (g : Raise P Q (inside C))
    (b₀ : Branch P (inside C) h q L l f x.toBed B)
    (r : Group M D P Q C x B (sons C x.m) F₁ H Y₂ Z₂)
    (w : Link C J a₀ x x₀ F (answers F₁ Z₂))
    (t : Brook.Ready M R a D E C j) (u : v.len ≤ M^2)
    (a₁ : On P C L X₀.1) (c : M < C.card)
    (s : Sent v m H (load v o₀ X₀) X₁) (p : m < C.card) :
    let U := Small.start C x (answers F₁ Z₂)
    ∃ y N H' l₀ p z,
      Edge M a D E v Q.mate J x₀ X₁ (sheet C J a₀ x F h l)
        C y (move (applyAll l₀) X₁) l₀ p z ∧
      Fixed M D P Q C h q L (.fork l f x.toBed x.nodes) y N H' ∧
      Sent v C.card H' X₀ (move (applyAll l₀) X₁) ∧
      (l₀.length:ℤ) = l ∧ (p:ℤ) = Meter.cost M (M^2) R C U y l ∧
      (z:ℤ) = Brook.bill M R a D C Q.mate j U y l := by
  obtain ⟨y,N,z,l₀,t',m',b,d,e,f'⟩ := (opens o g b₀ r w t u a₁ s p).step
  have k := r.children o g
  have t₀ := solves k b₀ b (rotated k b₀ (r.turn o g))
  have z₀ := Balance.raised_shift k b₀ c r.shifts b.shift
  have j := ((descend b₀).1.mul r.all_kept).mul b.turn.1
  have h₀ := (load_sent v o₀ b₀.center X₀).trans (s.weaken p.le)
  have hit : (C ∩ D).Nonempty :=
    ⟨_,mem_inter.mpr t.2.2.2.2.2⟩
  have au : Brook.Audit M P Q D C h q L (.fork l f x.toBed x.nodes) y :=
    .large c hit b₀ k (fun i a => (r.fixed i a).audit) b.trail
  exact ⟨y,N,_,l₀,t',m',d,⟨t₀,z₀,j,au⟩,h₀.trans (Sent.by_move ..),b.length,e,f'⟩


end
end FastLDMI.Harbor
