import FastLDMI.Shade.Release

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

def Stay (D C : Finset V) (i j : V) (x y : Store V K) (u : ℤ) :=
  Close (3*(u + joint x i j - joint y i j)) (travel D C i x) (travel D C i y)

theorem Stay.trans {w : Store V K} (r : Stay D C i j x y u) (t : Stay D C i j y w l) :
    Stay D C i j x w (u+l) := by
  unfold Stay at *
  exact (r.trans t).bigger (by omega)

theorem Stay.constant (k : travel D C i x = travel D C i y)
    (g : joint y i j ≤ joint x i j + u) : Stay D C i j x y u := by
  unfold Stay
  rw [k]; exact Close.self _ (by omega)

theorem Stay.separate (k : Close 3 (travel D C i x) (travel D C i y))
    (g : y.m i ≠ y.m j) : Stay D C i j x y 1 := by
  apply k.bigger
  have v := joint_nonneg x i j
  have a : joint y i j = 0 := if_neg g
  omega

variable [DecidableEq K]

theorem stay_layer (z : Scene P C x L) (a : Hunt.Action x.m x.B x.q p f C d)
    (i : V) (r : j ∈ C) (k : j ∈ D) :
    Stay D C i j x (Grove.clean C P.mate x d 1) 1 := by
  let w := Grove.layer C P.mate x d 1
  have y := Grove.Unit.interim z a
  have b := layer_edit (z.change a) D C i P.mate
  have c := release_edit y D C i
  have g := prune_edit D C i (release w)
  by_cases p : (release w).m i = (release w).m j
  · apply Stay.constant _ (Meter.shift_clean z a i (mem_univ _) j (mem_univ _))
    have h : ¬quiet D (part C (rename x d) (rename x d i)) :=
      marked (mem_part.mpr ⟨r,source_eq y p.symm⟩) k
    exact (b.same h).trans ((c.same h).trans (g.same (marked (mem_part.mpr ⟨r,p.symm⟩) k)))
  exact Stay.separate ((b.one.trans c.one).trans g.one) p


end
end FastLDMI.Shade
