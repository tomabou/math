import FastLDMI.Tier.Trail.Launch

/-! # Mates have the same outer directory entry -/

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



theorem owner (a : Stored E Y c h q N j₀) (p : c i) :
    Y.owner i = Y.owner (E.mate i) := by
  induction a generalizing i with
  | point z u => rw [z.openAt _ p,z.openAt _ ((z.single u (fun _ => 0)).mate _ p)]
  | pair z u => rw [z.openAt _ p,z.openAt _ ((z.pair u).mate _ p)]
  | fork b k ih => exact ih i p ⟨p,rfl⟩
  | held b k ih => rw [b.owner _ p,b.owner _ (b.face.mate _ p)]

theorem mate_owner (a : Cache E Y All u N) (i : V) :
    Y.owner i = Y.owner (E.mate i) :=
  owner (a.stored i trivial) ⟨trivial,rfl⟩

theorem no_hit (x : Store V K) (Y : Bin V K) (m : V → V) (w : V → ℤ) (a : ℕ) :
    History a ∅ m w Y (beginFrom x Y) :=
  ⟨fun _ j => (notMem_empty _ j).elim,fun _ _ _ _ => rfl,fun i =>
    Tag.miss fun ⟨_,_,d⟩ => notMem_empty _ d⟩

end
end FastLDMI.Tier.Trail
