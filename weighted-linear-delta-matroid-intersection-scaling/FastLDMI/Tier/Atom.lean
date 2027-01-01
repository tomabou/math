import FastLDMI.Tier.Disk

/-!
# Fully exposed leaves

The alternating matrix witnessing a leaf is local to that leaf. While
some ancestors are deferred there may be no single stored matrix whose
principal pivots could provide all these witnesses simultaneously.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

variable {P₀ : Book V K} {d : Disk V K} {Y : Bin V K} {j₀ : U}

variable {X R J₀ : Matrix V V K}

def Book.plain (P : Book V K) (X : Matrix V V K) := {P.toInput with mat := X}

structure Atom (P : Book V K) (Y : Bin V K) (C : V → Prop) (M : Polar.Change V K)
    (X L : Matrix V V K) : Prop where
  openAt : ∀ i, C i → Y.owner i = none
  zero : ∀ i, C i → P.offset i = 0
  alt : Alt X
  coord : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → block e M = screen (L.submatrix e e) (X.submatrix e e)

theorem covers_empty {T : Table U K} {D : Finset U → Prop}
    (g : T.Good k) (m : T.legal ∅) (quiet : D ∅) (y : T.fee ∅ = 0)
    (z : Vertical T.map) : Covers T D k (emptyPlane U K) := by
  refine .direct g ⟨∅,m,quiet,?_⟩
  have c := coord_layer ∅ T.q (K := K)
  rw [score_eq,show cost T.q ∅ = 0 from sum_empty,← y] at c
  exact Layer.change c (vertical_empty z.projects g.iso).symm (Same.refl _)

namespace Atom
variable (a : Atom P Y C M X L)
include a
omit [Fintype V]

omit [DecidableEq V] in
theorem tile (s : Span C e) (q : V → ℤ) :
    P.tile e q M = (P.plain X).tile e q L := by
  have h : (∑ i, P.offset (e i)) = 0 := sum_eq_zero fun i _ => a.zero _ (s.mem i)
  simp [Book.tile,Input.tile,Book.plain,h,a.coord s]
  rfl

theorem face (y : Arbor.Face (P.plain X) C h q L)
    (u : P.mate h = h → OrdinaryPoint (P.plain X) C h L) :
    Cluster P C h q M := by
  refine ⟨y.center,y.mate,y.isolated,y.parity,?_,?_,?_⟩
  · intro p U _ _ e s z
    rw [a.tile s]
    exact (u p).law s a.alt z
  · intro U _ _ e s k b
    rw [a.tile s]
    exact y.good s k b
  intro U _ _ e s k b
  rw [a.tile s]
  exact covers_empty (y.good s k b) (by intro i n; simp at n) (P.quiet_empty e)
    (by simp [Input.tile,cost]) (screen_projects _ _).vertical

theorem single (u : OrdinaryPoint (P.plain X) C h L) (q : V → ℤ) :
    Cluster P C h q M := a.face (u.face a.alt q) (fun _ => u)

theorem pair (u : Pair (P.plain X) C h q L R J₀) :
    Cluster P C h q M := a.face (u.face a.alt) (fun t => (u.no_fixed u.hub t).elim)

omit [DecidableEq V] in
theorem congr (g : Agrees C q r M N) : Atom P Y C N X L :=
  ⟨a.openAt,a.zero,a.alt,fun s => (block_eq s g.2).trans (a.coord s)⟩

omit [DecidableEq V] in
theorem retag (n : Retag C h v N M) (b : C h) (y : Retouch C h v R L) :
    Atom P Y C N X R := by
  refine ⟨a.openAt,a.zero,a.alt,?_⟩
  intro U _ _ e s
  obtain ⟨k,u⟩ := s.fill h b
  rw [n s k u,y s k u,a.coord s,screen,screen,← Matrix.mul_assoc,basis_mul]

end Atom

end
end FastLDMI.Tier
