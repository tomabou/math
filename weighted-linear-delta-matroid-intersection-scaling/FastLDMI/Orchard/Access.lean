import FastLDMI.Orchard.Side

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


theorem legal (s : Road M R P Q D E C h q L τ r I t) : Shear.ListOK C r := by
  intro o g
  have z := (s.reach q 0 (by simp)).ok o g
  exact {z with scope := (s.inside o g).1}

local notation "o₀" => (stamp C h l f (Store.toBed x))

theorem open_basis (w₀ : Frame M R P Q D E C h q L l f x B) (a : On P C L X₀.1)
    (v : Axis V) (i : V) : On P (part C x.m i) B (Harbor.load v o₀ X₀).1 :=
  Harbor.child (On.down a w₀.scope.forest.toSurface w₀.branch) w₀.branch.low i

def Next (level : ℕ) (E : Finset V) := 3^(level+1)*E.card ≤ 4^(level+1)

theorem last (s : Next level E)
    (g : Frame M R P Q D E C h q L l f x B) (a : On P C L X₀.1)
    (k : ∀ i, ¬ Large M E.card D (part C x.m i))
    (p : Spring.Prepared v (C.card-1) [o₀] X₀ X₁) :
    Ready M R level P Q D C x B (siblings C x.m none) (C.card-1) X₁ := by
  refine ⟨Subset.rfl,fun _ d => g.toOld.kid g.big.size g.branch g.forest d,
    fun i _ => Nat.le_sub_one_of_lt (Small.decrease g.branch i),
    fun i _ => Fits.side s (k i),?_⟩
  intro i _
  have e : Sent v (C.card-1) 1 (Harbor.load v o₀ X₀) X₁ := p.first
  rw [e.table,transpose_one,Matrix.one_mul,Matrix.mul_one]
  intro U _ _ e b
  exact open_basis (X₀:=X₀) g a v i b

theorem inner (s : Next level E)
    (g : Frame M R P Q D E C h q L l f x B) (a : On P C L X₀.1)
    (z : Road M R P Q D E (part C x.m i) i x.q B (x.nodes i) r I t)
    (p : Spring.Prepared v (I.card-1) (o₀::r) X₀ X₁) :
    Ready M R level P Q D C x B (siblings C x.m (some i)) (I.card-1) X₁ := by
  have u (j) (e : j ∈ (sons C x.m).erase i) : 4*(part C x.m j).card < E.card :=
    other (card_le_card g.sub) z.base.big.wide (mem_erase.mp e).1
  refine ⟨erase_subset ..,fun _ d => g.toOld.kid g.big.size g.branch g.forest (mem_erase.mp d).2,
    fun j e => by have := u j e;have := z.last.1.wide;omega,?_,?_⟩
  · intro j e
    exact Fits.side s (fun b => by have := b.wide;have := u j e;omega)
  intro j e
  exact p.first.prior (legal z) (Amber.disjoint C (mem_erase.mp e).1) (open_basis (X₀:=X₀) g a v j)


end
end FastLDMI.Orchard
