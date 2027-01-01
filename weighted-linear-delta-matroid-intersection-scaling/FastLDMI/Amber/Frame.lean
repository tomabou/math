import FastLDMI.Glen.Local
import FastLDMI.Sift.Peak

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


structure Large (M a : ℕ) (D C : Finset V) : Prop where
  size : M < C.card
  hit : (C ∩ D).Nonempty
  wide : 3*a < 4*C.card

theorem disjoint {μ : V → V} (C : Finset V) (t : i ≠ j) :
    Disjoint (part C μ i) (part C μ j) := by
  rw [disjoint_left]
  exact fun _ g e => t ((mem_part.mp g).2.symm.trans (mem_part.mp e).2)

theorem other {μ : V → V} (b : C.card ≤ a)
    (t : 3*a < 4*(part C μ i).card) (d : j ≠ i) :
    4*(part C μ j).card < a := by
  have z := card_le_card (union_subset (smaller C μ j) (smaller C μ i))
  rw [card_union_of_disjoint (disjoint C d)] at z
  omega

theorem Large.member (t : Large M a D (part C μ i)) (s : Surface P (inside C) b B)
    (e : μ = b.m) : i ∈ sons C μ := by
  subst μ
  obtain ⟨j,g⟩ := t.hit
  obtain ⟨u,v⟩ := mem_part.mp (mem_inter.mp g).1
  exact v ▸ source s u

structure Base (M R : ℕ) (P Q : Input V K) (D E C : Finset V) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (τ : Twig V K) : Prop extends Old M R P Q D C h q L τ where
  big : Large M E.card D C
  sub : C ⊆ E

structure Frame (M R : ℕ) (P Q : Input V K) (D E C : Finset V) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (l : ℤ) (f : V → K) (x : Store V K) (B : Matrix V V K) : Prop
    extends Base M R P Q D E C h q L (.fork l f x.toBed x.nodes) where
  branch : Branch P (inside C) h q L l f x.toBed B
  forest : Forest P (inside C) x B

theorem Base.frame (u : Base M R P Q D E C h q L τ) (s : 3 ≤ M) :
    ∃ l f x B, τ = .fork l f x.toBed x.nodes ∧ Frame M R P Q D E C h q L l f x B := by
  have b := u.scope.valid
  cases b with
  | point e => exact (u.scope.ordinary h u.root e.fixed).elim
  | pair p =>
    have b : C ⊆ {h,P.mate h} := fun i d => by
      rw [mem_insert,mem_singleton]
      exact (p.two i).mp d
    have := (card_le_card b).trans (card_insert_le ..)
    rw [card_singleton] at this
    have := u.big.size
    omega
  | @fork _ _ _ _ l f b B a g kids =>
    exact ⟨l,f,⟨b,a⟩,B,rfl,u,g,g.low,kids⟩

theorem Frame.next (w : Frame M R P Q D E C h q L l f x B)
    (a : Large M E.card D (part C x.m i)) :
    Base M R P Q D E (part C x.m i) i x.q B (x.nodes i) :=
  ⟨w.toOld.kid w.big.size w.branch w.forest (a.member w.branch.low rfl),a,
    (Small.smaller _ _ _).trans w.sub⟩


end
end FastLDMI.Amber
