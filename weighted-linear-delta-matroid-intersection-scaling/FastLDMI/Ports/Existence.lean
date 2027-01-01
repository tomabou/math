import FastLDMI.Ports.Choose

/-!
# Existence of a successful port test using the matrix on child supports

The argument is field independent. The port vectors belonging to
actual choices need not individually realize the unit vectors.
-/
open Matrix Finset Sum LDMI FastLDMI.Star
open scoped Matrix symmDiff
namespace FastLDMI.Polar
open Bundle

variable {V I K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {g : V → I} {E : Rep V K} {B : Matrix V V K} {A : Choices g K}
  {h : V} {f r : V → K} {a : Heads g}

theorem Same.apart {P R : Rep V K} (h : Same P R) (E : Rep V K) :
    Apart P E ↔ Apart R E := by simp only [Apart,h.on_iff]

theorem Bundle.coordinate (g : V → I) (J : Finset V) :
    Same (direct g fun i => graph (cut g i J) (0 : Matrix _ _ K)) (graph J 0) := by
  refine Same.eq_of_on (coord_plane _) (plane (fun i => coord_plane _)) ?_
  intro x e
  rw [graph_on,zero_mulVec] at e
  rw [on_iff]
  intro i
  rw [graph_on,zero_mulVec,cut_bot,e,atV_zero]

def Bundle.paste (g : V → I) (s : ∀ i, Finset (Part g i)) : Finset V :=
  univ.filter fun j => (⟨j,rfl⟩ : Part g (g j)) ∈ s (g j)

omit [Fintype I] in
theorem Bundle.cut_paste (g : V → I) (s : ∀ i, Finset (Part g i)) (i : I) :
    cut g i (paste g s) = s i := by
  ext ⟨j,e⟩; subst i; simp [paste]

namespace Port

theorem admit (e : Plane E) (full : ∀ i, Full (a i) (A i)) :
    Accept A E ↔ ∃ J, Picks a J ∧ Apart (graph J 0) E := by
  rw [exchange (B := fun i => Stars (a i)) e
    (fun i => Or.inr ⟨a i,full i,full_stars ..⟩)]
  constructor
  · rintro ⟨P,h,t⟩
    choose j y using h
    let J := paste g fun i => pattern (j i) (a i)
    have z (i) : cut g i J = pattern (j i) (a i) := cut_paste .. 
    have k : P = fun i => graph (cut g i J) 0 := funext fun i => by rw [z]; exact y i
    rw [k,(coordinate g _).apart] at t
    exact ⟨J,fun i => ⟨_,z i⟩,t⟩
  · rintro ⟨J,p,t⟩
    refine ⟨fun i => graph (cut g i J) 0,fun i => ?_,((coordinate g J).apart E).mpr t⟩
    obtain ⟨j,q⟩ := p i
    exact ⟨j,by simp only [q]⟩

def RealTest (A : Choices g K) (B : Matrix V V K) (h : V) (f r : V → K) :=
  ∃ P : Family g K, (∀ i, A i (P i)) ∧ Tests (fuse h f B * direct g P) h r

theorem test_iff (full : ∀ i, Full (a i) (A i))
    (alt : Alt B) (n : f h = 1) (u : r ≠ 0) :
    RealTest A B h f r ↔
      ∃ d, Distinct (hub a) d ∧ Tests (fuse h f B * graph (spread (hub a) d) 0) h r := by
  obtain ⟨R,o⟩ := opposite_exists h r u
  have x := fuse_count n alt
  let E := (fuse h f B)⁻¹ * R
  have q (P : Rep V K) (p : Plane P) (e : Even P) :
      Tests (fuse h f B * P) h r ↔ Apart P E := by
    rw [o.test (x.toIso.map p) (x.even p e),x.toIso.pull]
  have g₀ : RealTest A B h f r ↔ Accept A E := by
    unfold RealTest Accept
    refine exists_congr fun P => and_congr_right fun t => ?_
    exact q _ (plane (fun i => (full i).plane _ (t i))) (even (fun i => (full i).even (t i)))
  rw [g₀,admit (x.toIso.inv.map o.plane) full]
  have s (d) (w : Distinct (hub a) d) := q _ (coord_plane (spread (hub a) d))
    ((graph_shows ..).even (coord_plane _) w.even)
  constructor
  · rintro ⟨J,p,t⟩
    obtain ⟨d,w,rfl⟩ := p.spread
    exact ⟨d,w,(s d w).mpr t⟩
  · rintro ⟨d,w,t⟩
    exact ⟨_,w.picks,(s d w).mp t⟩

theorem arm_iff (full : ∀ i, Full (a i) (A i))
    (alt : Alt B) (n : f h = 1) (u : r ≠ 0) (z : r h = 0) :
    RealTest A B h f r ↔ Pass (hub a) B f r := by
  rw [test_iff full alt n u,pass_iff]
  exact exists_congr fun _ => and_congr_right fun w => probe_test alt w.even n z u

theorem empty_fuse (alt : Alt B) (n : f h = 1) :
    Same (graph ∅ 0) (fuse h f B * graph ∅ 0) := by
  refine Same.eq_of_on ((fuse_count n alt).toIso.map (coord_plane _)) (coord_plane _) ?_
  rintro _ ⟨x,rfl⟩
  have v : pos (graph ∅ (0 : Matrix V V K) *ᵥ x) = 0 := by
    rw [← pos_eq,graph_vec,bot_put,zero_mulVec]
  rw [graph_on,zero_mulVec,pos_eq,fuse,← mulVec_mulVec,← mulVec_mulVec,basis_mv]
  change fan h f *ᵥ pos (slide B *ᵥ (graph ∅ 0 *ᵥ x)) = 0
  rw [slide_mv]; change fan h f *ᵥ pos (graph ∅ 0 *ᵥ x) = _
  rw [v,mulVec_zero]

theorem hub_iff (full : ∀ i, Full (a i) (A i))
    (alt : Alt B) (n : f h = 1) (d : r h ≠ 0) :
    RealTest A B h f r := by
  have u : r ≠ 0 := fun z => d (congrFun z h)
  rw [test_iff full alt n u]
  refine ⟨∅,distinct_iff.mpr (by simp),?_⟩
  have p : pattern h h = ∅ := by simp [pattern]
  have t := (Ray.unit h h).tests (r := r) |>.mpr (by rw [dot_unit]; exact d)
  rw [p] at t
  rw [show spread (hub a) ∅ = ∅ from by simp [spread],← (empty_fuse alt n).tests]
  exact t

end Port
end FastLDMI.Polar
