import FastLDMI.Harbor.All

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


structure Link (C J : Finset V) (a : Option V) (x x₀ : Store V K) (F : V → Store V K)
    (S : V → Answer V K) : Prop where
  attach : Outputs S (attachVal a F x₀)
  keeps : Keep J C x₀ (Small.start C x S)
  sub : J ⊆ C
  less : J.card < C.card
  one : ∀ i ∈ J, ∀ j ∈ J, x.m i = x.m j

theorem bottom (p : C.Nonempty) (x x₀ : Store V K) (F : V → Store V K)
    (Z : V → Matrix V V K) :
    Link C ∅ none x x₀ F (answers F Z) :=
  ⟨fun _ => rfl,fun _ e => (notMem_empty _ e).elim,empty_subset _,card_pos.mpr p,
    fun _ e => (notMem_empty _ e).elim⟩

theorem link (d : Branch P (inside C) h q L l f x.toBed B)
    (p : Children n P Q C x B (answers (Function.update F i x₀) Z₂) Y₂) :
    Link C (part C x.m i) (some i) x x₀ F (answers (Function.update F i x₀) Z₂) := by
  refine ⟨fun _ => rfl,?_,smaller ..,decrease d _,fun _ a _ g =>
    (mem_part.mp a).2.trans (mem_part.mp g).2.symm⟩
  have t := Balance.new_piece p i
  change Keep (part C x.m i) C (Function.update F i x₀ i) _ at t
  rwa [Function.update_self] at t

local notation "o₀" => (stamp C h l f (Store.toBed x))

theorem opens (o : Forest P (inside C) x B) (g : Raise P Q (inside C))
    (b₀ : Branch P (inside C) h q L l f x.toBed B)
    (r : Group M D P Q C x B (sons C x.m) F₁ H Y₂ Z₂)
    (w : Link C J a₀ x x₀ F (answers F₁ Z₂))
    (t : Brook.Ready M R a D E C j) (u : v.len ≤ M^2)
    (a₁ : On P C L X₀.1)
    (s : Sent v m H (load v o₀ X₀) X₁) (p : m < C.card) :
    River.Opens M R a P Q D E C J v j h q L B l f x (answers F₁ Z₂) Y₂ a₀ F x₀ X₁ := by
  have k := r.children o g
  have b : On Q C (blockMap x.m Y₂) X₁.1 := r.table o g (a₁.down (crown_forest b₀ o).toSurface b₀) s
  exact ⟨k,b₀,t,u,w.attach,w.keeps,w.sub,w.less,
    b.inlet k w.one,tested k b₀ (r.turn o g) s p⟩


end
end FastLDMI.Harbor
