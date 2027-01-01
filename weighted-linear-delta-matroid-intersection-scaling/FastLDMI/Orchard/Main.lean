import FastLDMI.Orchard.Access

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Orchard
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

open Amber
variable {level rate : ℕ}

variable {w : Work V K}

variable {p₁ p₂ : Pulse (Family V K)}


local notation "o₀" => (stamp C h l f (Store.toBed x))

theorem apart (C : Finset V) (μ : V → V) (i : V) :
    Disjoint (part C μ i) (zone C μ (siblings C μ (some i))) :=
  zone_disjoint (notMem_erase _ _)

theorem pass (g : Frame M R P Q D E C h q L l f x B) (a : On P C L X₀.1)
    (z : Road M R P Q D E (part C x.m i) i x.q B (x.nodes i) r I t)
    (p : Spring.Prepared v (I.card-1) (o₀::r) X₀ X₁)
    (k : Harbor.Group M D P Q C x B (siblings C x.m (some i)) F H Y₂ Z₂)
    (d : Sent v (I.card-1) H X₁ X₂) :
    let U := move H (Harbor.load v o₀ X₀)
    On P (part C x.m i) B U.1 ∧ Spring.Prepared v (I.card-1) r U X₂ := by
  have b := apart C x.m i
  exact ⟨On.keep (open_basis (X₀:=X₀) g a v i) k.confined b,
    p.first.next (legal z) k.confined b.symm d⟩

theorem finish (g : Frame M R P Q D E C h q L l f x B)
    (z : Road M R P Q D E (part C x.m i) i x.q B (x.nodes i) r I t)
    (k : Harbor.Group M D P Q C x B (siblings C x.m (some i)) F H Y₂ Z₂)
    (b : Fixed M D P Q (part C x.m i) i x.q B (x.nodes i) y N H₁)
    (e : Sent v (part C x.m i).card H₁ (move H (Harbor.load v o₀ X₀)) X₃) :
    Harbor.Group M D P Q C x B (sons C x.m) (Function.update F i y) (H*H₁)
        (Function.update Y₂ i N) (Function.update Z₂ i H₁) ∧
    Sent v (part C x.m i).card (H*H₁) (Harbor.load v o₀ X₀) X₃ := by
  have u := z.base.big.member g.branch.low rfl
  have c := k.add u (notMem_erase _ _) b
  rw [siblings,insert_erase u] at c
  exact ⟨c,(Sent.by_move v _ _ _).trans e⟩

theorem rest_sent (p : Spring.Prepared v n [o] X₀ X₁)
    (d : Sent v n H X₁ X₂) : Sent v n H (Harbor.load v o X₀) X₂ := by
  have a : Sent v n 1 (Harbor.load v o X₀) X₁ := p.first
  simpa using a.trans d


end
end FastLDMI.Orchard
