import FastLDMI.Tier.Route.Test

/-! # Constructing all response witnesses without using a search primitive -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}


def rootmap (z : Locus policy F) (e : V ≃ Fin m) (B : Matrix V V K) :=
  slide (Stream.root e B) * z.entry e k le_rfl

structure Candidate (z : Locus policy F) (r : Axis V) (e : V ≃ Fin m) (B : Matrix V V K)
    (X : Square K m k) (D : Finset (Fin m)) : Prop where
  matrix : X = Trial.overlay (result r e F B) (z.stored e)
  alt : Alt B
  valid : Respects (-(z.stage k).q) (z.stage k).q B
  balanced : Balanced e F D
  tight : z.budget e D k = score (z.prices e k) ∅
  showAt : Shows (rootmap z e B * graph D 0) ∅

structure Witness (z : Locus policy F) (e : V ≃ Fin m) (X : Square K m k)
    (D : Finset (Fin m)) (α : Fin k) (Z : Square K m k)
    (J : Finset (Fin m)) (b : Fin m) : Prop where
  ready : Trial.Applied e F X α (z.probe e α Z)
  prices : Along (lower e (F α)) (e (F α).item.hub) (lower e (F α)) (e (F α).item.hub)
    (F α).item.len (correction e (F α) Z)
  cert : Attained (z.probe e α Z * graph (Trial.restricted e (F α) D) 0)
    (lower e (F α)) (e (F α).item.hub) (F α).item.len J b

namespace Candidate
variable {z : Locus policy F} (h : Candidate z r e B X D)
include h

theorem root_price : Preserves (z.prices e k) (z.prices e k) (slide (Stream.root e B)) :=
  slide_preserves (root_alt e h.alt) (fun i j n =>
    h.valid (i:=e.symm i) (j:=e.symm j) n)

theorem eligible : z.Eligible e D := by
  refine ⟨h.balanced,?_⟩
  apply back (z.ceiling h.balanced _) ((z.rotates e _).toIso.map (coord_plane _)) h.root_price
  rw [← Matrix.mul_assoc,h.tight]
  exact ⟨∅,h.showAt,rfl⟩

theorem witness (α : Fin k) : ∃ Z J b, Witness z e X D α Z J b := by
  obtain ⟨Z,y,v⟩ := z.extract r e h.alt h.valid α
  obtain ⟨J,b,t⟩ := z.local_test h.eligible α y
  rw [h.matrix]
  exact ⟨Z,J,b,z.report e v,(z.step α).correction_along y,t⟩

theorem tests : Trial.Tests e F X D := by
  intro α
  obtain ⟨Z,J,b,g⟩ := h.witness α
  exact ⟨_,J,b,g.ready,g.cert.1,g.cert.2.1⟩

end Candidate


end
end FastLDMI.Tier.Route
