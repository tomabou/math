import FastLDMI.Dell.Whole

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Dell
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {o' : Event V K} {ζ : Option (Event V K)}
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


open Orchard
variable {w : Work V K} {seed : Store V K} {p₁ p₂ : Pulse (Family V K)}

variable [DecidableEq K]


def serve (kern : MM.Kernels) (v : Axis V) (M R : ℕ) (D : Finset V)
    (μ : V → V) (old new : V → ℤ) (seed : Store V K) : Work V K :=
  fun C h q τ X => do
    let i ← Pulse.read μ h
    let b ← equal v i h
    test b (fun _ => Glen.skip v h q τ X)
      (fun _ => Fir.solve kern v M R D μ old new seed C h q τ X)

theorem serve_ok (b : Glen.Plan kern K v M β R) (g : Whole M R P Q D x L)
    (u : h ∈ sons univ x.m) (a : On P (part univ x.m h) L X₀.1) :
    let v₀ := serve kern v M R D P.mate P.pay Q.pay x (part univ x.m h) h x.q (x.nodes h) X₀
    Finished v M D P Q (part univ x.m h) h x.q L (x.nodes h) X₀ v₀.val ∧
      (P.mate h = h → v₀.val.1.q h = x.q h) ∧
      (v₀.time:ℤ)+↑(800*(v.len+1):ℕ) ≤
        (Fir.tariff β R:ℤ)*debit M R (3*R) D (part univ x.m h) (Balance.old x h) v₀.val.1 := by
  simp only [serve,bind_val,bind_time,test_val,test_time,Pulse.read,equal,decide_eq_true_eq,
    Balance.old]
  by_cases z : P.mate h = h
  · rw [if_pos z,if_pos z]
    have s := Glen.skip_ok (D:=D) (tree_forest (g.branch u) g.raise.alt) (g.clipped u)
      (g.within u) (g.unchanged u z) v M X₀
    have m : h ∈ part univ x.m h := mem_part.mpr (mem_sons.mp u)
    have r := (b.basic m D).2.2
    have p := Fir.cheap b m (s.mono
      (show 55*(v.len+1) ≤ 1000000000*(β*radius M (part univ x.m h) D) by omega)) (3*R)
    exact ⟨p.1,fun _ => rfl,by have := p.2;omega⟩
  rw [if_neg z,if_neg z]
  have s := Fir.solve_ok b (g.active u z) (X₀:=X₀) a x
  exact ⟨s.1,fun u => (z u).elim,by have := s.2;omega⟩

def Singles (P : Input V K) (x : Store V K) (G : Finset V) (F : V → Store V K) :=
  ∀ i ∈ G, P.mate i = i → (F i).q i = x.q i

theorem singles_add (w : Singles P x G F) (p : P.mate i = i → y.q i = x.q i) :
    Singles P x (insert i G) (Function.update F i y) := by
  intro j g e
  by_cases h : j = i
  · subst j;rw [Function.update_self];exact p e
  rw [Function.update_of_ne h]
  exact w j ((mem_insert.mp g).resolve_left h) e


end
end FastLDMI.Dell
