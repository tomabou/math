import FastLDMI.Arms.Network

/-! # On a cycle all complementary coefficients vanish -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s : Finset V} {X : I → Site V K} {D : Finset I}
    {i j k : I} {z v : V → K}

omit [DecidableEq V] in
theorem Site.off.dot (a : (X i).off v) (b : Supp (X i).zone z) :
    z ⬝ᵥ v = v (X i).pivot * ((X i).normal ⬝ᵥ z) := by
  rw [support_dot b (w := v (X i).pivot • (X i).normal) a,dotProduct_comm,
    smul_dotProduct,smul_eq_mul]

omit [DecidableEq V] in
theorem isolate_row {c : K} {u : V → K} (g : Alt B) (a : Supp s z)
    (b : ∀ i ∈ s, (B *ᵥ z) i = c * u i)
    (m : ∃ x, Null B s x ∧ u ⬝ᵥ x ≠ 0) : Null B s z := by
  obtain ⟨x,k,e⟩ := m
  have q : ∀ i ∈ s, (B *ᵥ z) i = (c • u + (0 : K) • u) i := by
    intro i n; rw [b i n,zero_smul,add_zero,Pi.smul_apply,smul_eq_mul]
  have p := functional g k a q
  rw [zero_mul,add_zero] at p
  refine ⟨a,fun i n => ?_⟩
  change (B *ᵥ z) i = _
  rw [b i n,(mul_eq_zero.mp p).resolve_right e,zero_mul]

namespace RingChoice
variable {Y : I → Finset V} (a : RingChoice h B s X D Y)
include a

omit [DecidableEq V] in
theorem internal (m : i ∈ D) (n : j ∈ D) (e : arc B X i j)
    (l : k ∈ D) (p : k ≠ i) {u : V → K} (r : flat B (Y j) (X j).normal u)
    {x : V} (w : x ∈ Y k) : (B *ᵥ u) x = 0 := by
  by_cases step : k = j
  · subst k; exact r.1.2 _ w
  have g : ¬(X k).feeds (X j) B := fun q => p ((a.cycle.incoming _ n).unique
    ⟨l,step,q⟩ ⟨m,e⟩)
  exact (a.orth j n k l (Ne.symm step)).missed g (Site.Active.inside (a.local_set _ n) r)
    (a.local_set k l w)

theorem zero (m : i ∈ D) (l : Null B (D.biUnion Y) z) :
    (X i).normal ⬝ᵥ piece (Y i) z = 0 := by
  classical
  obtain ⟨j,⟨n,e⟩,_⟩ := a.cycle.outgoing i m
  let w := echo B (Y j) (X j).normal
  have r : flat B (Y j) (X j).normal w := (a.broken n).flat _
  have w₀ : Supp (D.biUnion Y) w := r.1.1.mono fun _ k => mem_biUnion.mpr ⟨j,n,k⟩
  have p : z ⬝ᵥ B *ᵥ w = 0 := by
    rw [Star.alternate a.clean.alt,
      support_dot w₀ (v := B *ᵥ z) (w := 0) (fun i h => l.2 i h),dotProduct_zero,neg_zero]
  rw [← a.parts l.1,sum_dotProduct,sum_eq_single_of_mem _ m] at p
  · have t := (a.orth _ n _ m e.1.symm w (a.line n)).dot
      ((piece_supp (Y i) z).mono (a.local_set i m))
    exact (mul_eq_zero.mp (t.symm.trans p)).resolve_left (a.touched m n e)
  intro k b f
  exact (support_dot (piece_supp _ _) (w := 0) fun _ h => a.internal m n e b f r h).trans
    (dotProduct_zero _)

theorem section_off (m : i ∈ D) (l : Null B (D.biUnion Y) z) :
    (X i).inside (piece (Y i) z) :=
  ⟨(piece_supp _ _).mono (a.local_set i m),a.zero m l⟩

theorem local_null (m : i ∈ D) (l : Null B (D.biUnion Y) z) :
    Null B (Y i) (piece (Y i) z) := by
  classical
  have e := a.broken m
  have p := e.detect (fun _ => e.line (a.echo_ne m)) (e.flat _) (a.echo_ne m)
  let r := ∑ j ∈ D.erase i, B *ᵥ piece (Y j) z
  have q : (X i).off r := by
    apply Site.off.total
    intro j n
    obtain ⟨k,t⟩ := mem_erase.mp n
    exact a.orth _ t _ m k _ (a.section_off t l)
  have key (x) (n : x ∈ Y i) : (B *ᵥ piece (Y i) z) x = (-r (X i).pivot) * (X i).normal x := by
    have v : (B *ᵥ z) x = 0 := l.2 _ (mem_biUnion.mpr ⟨i,m,n⟩)
    rw [← a.parts l.1,mulVec_sum,← add_sum_erase _ _ m,Pi.add_apply] at v
    rw [eq_neg_of_add_eq_zero_left v]
    change -r x = _
    rw [q x (a.local_set _ m n),neg_mul]
  exact isolate_row a.clean.alt (piece_supp _ _) key p

end RingChoice
end FastLDMI.Arms
