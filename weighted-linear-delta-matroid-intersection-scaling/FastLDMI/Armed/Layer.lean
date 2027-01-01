import FastLDMI.Armed.Drop
import FastLDMI.Meter.Unit
import FastLDMI.Leap.Stretch

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {G H : Charge V K} {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}

variable [DecidableEq K]
theorem sane (z : Scene P C x L) (a : Hunt.Action x.m x.B x.q p f C d) :
    Sane C (rename x d) := by
  constructor
  intro i k
  have r := (z.change a).fixed i
  exact mem_sons.mpr ⟨(Stage.group z a _ _ r.symm).mp k,r⟩

theorem coarser (e : Arbor.Change P x L d u) (g : x.m i = x.m j) :
    rename x d i = rename x d j :=
  e.rename_iff.mpr (by rw [← e.stable i,g,e.stable])

theorem layer_step (r : Rule C J t G) (z : Scene P C x L)
    (a : Hunt.Action x.m x.B x.q p f C d) :
    total G C (Grove.clean C P.mate x d 1) ≤ total G C x +
      ∑ h ∈ sons C (rename x d), extra J t (part C (rename x d) h) := by
  refine (prune r _).trans ((release_le r (sane z a) (Grove.Unit.interim z a)).trans ?_)
  rw [regroup G (sane z a) (x:=x) (fun i _ j _ g => coarser (z.change a) g),
    ← sum_add_distrib]
  exact sum_le_sum fun _ g => layer_point r (z.change a) P.mate g

theorem jump (r : Rule C J t G) (k : J ⊆ C) (z : Scene P C x L)
    (v : Leap.High C x p f h) (u : ℤ) :
    total G C (Leap.soar C x h f u) ≤ total G C x := by
  apply (prune r _).trans
  rw [single G (v.hub z) (x:=Leap.raised C x h f u) (fun i h => (v.iff z i).mpr h),
    single G (v.hub z) (x:=x) (fun i h => (v.iff z i).mpr h)]
  simp only [Leap.raised,Leap.lengthen,if_pos rfl]
  exact (prolong r (Subset.refl _) ..).trans (by rw [extra_zero t k,add_zero])


end
end FastLDMI.Armed
