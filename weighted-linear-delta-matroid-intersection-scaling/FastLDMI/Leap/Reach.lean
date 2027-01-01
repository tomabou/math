import FastLDMI.Leap.Forest

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

namespace High
variable (z : Scene P C x L) (t : Beam C x.q p f) (v : High C x p f h)
include z v t

theorem travel (s : 0 < u) :
    Travel C x.q (upward C x h u) L ((sweep x h f).forward * L)
      f (f ᵥ* (sweep x h f).back) u := by
  refine Travel.shear (coherent z h f) (fun _ _ k => z.link k) z.border z.forest.whole.2.1 ?_ ?_ f
  · intro i j g
    have := order z t v g
    dsimp only [upward]
    split_ifs <;> omega
  intro i j g
  have := order z t v (back_of_forward g)
  dsimp only [upward]
  split_ifs <;> omega

theorem blank (i : V) (n : i ≠ x.m h) :
    (f ᵥ* (sweep x h f).back) i = 0 := by
  by_cases b : i ∈ C
  · have y := (iff z v i).mpr b
    simp only [vecMul,Decision.entry]
    rw [dotProduct_comm, Decision.column, Scan.col,sub_dotProduct,smul_dotProduct,smul_eq_mul,
      Star.unit_dot,Star.unit_dot]
    simp [Decision.rate,sweep,y,Ne.symm n,div_mul_cancel₀ _ v.fit.2.2]
  have a : Borderless (inside C) (sweep x h f).back :=
    fun _ _ g => z.link ((coherent z h f).localBack g)
  exact (t.move a (order z t v)).localize _ b

theorem beam (u : ℤ) : Beam C (upward C x h u) (p+u) (f ᵥ* (sweep x h f).back) := by
  have a : Borderless (inside C) (sweep x h f).back :=
    fun _ _ g => z.link ((coherent z h f).localBack g)
  refine ⟨(t.move a (order z t v)).localize,?_⟩
  intro i r
  have y : i = x.m h := by by_contra o; exact r (blank z t v i o)
  rw [y,upward,if_pos (hub z v),if_pos rfl,v.fit.2.1]

theorem raw (s : 0 < u) :
    Pass P C x L p f u (raised C x h f u) ((sweep x h f).forward * L)
      (f ᵥ* (sweep x h f).back) := ⟨scene z t v s,beam z t v u,travel z t v s⟩
end High

def basis (C : Finset V) (x : Store V K) (h : V) (f : V → K) (u : ℤ)
    (L : Matrix V V K) :=
  (Prune.shear univ (raised C x h f u)).forward * ((sweep x h f).forward * L)

def signal (C : Finset V) (x : Store V K) (h : V) (f : V → K) (u : ℤ) :=
  (f ᵥ* (sweep x h f).back) ᵥ* (Prune.shear univ (raised C x h f u)).back

theorem High.pass (z : Scene P C x L) (t : Beam C x.q p f) (v : High C x p f h)
    (s : 0 < u) :
    Pass P C x L p f u (soar C x h f u) (basis C x h f u L) (signal C x h f u) := by
  have k := High.raw z t v s
  have w := k.compose (clipped k.scene k.beam univ)
  rw [add_zero] at w; exact w


end
end FastLDMI.Leap
