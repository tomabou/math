import FastLDMI.Forest.Leaf

/-!
# Closing a price table at a prescribed terminal set

A terminal is represented by a singleton child with only its empty
choice. The swap at the prescribed set is done outside those children.
Each terminal price is therefore counted exactly once.
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
variable {V I K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {J t : Finset V} {B : Matrix V V K} {P : Rep V K} {q : V → ℤ}

theorem turn_coord (K : Type) [Field K] (t J : Finset V) :
    Same (graph (J ∆ t) 0) (turn K t * graph J 0) := by
  apply Same.eq_of_on ((turn_iso ..).map (coord_plane _)) (coord_plane _)
  intro x e
  rwa [turn_on,graph_on,zero_mulVec,turn_bot,← zero_mulVec (top (J ∆ t) x),
    ← graph_on] at e

theorem flip_sum (t : Finset V) (q : V → ℤ) :
    ∑ i, flipPrice q t i = ∑ i, q i - 2 * cost q t := by
  have e (i) : flipPrice q t i = q i - 2 * (if i ∈ t then q i else 0) := by
    unfold flipPrice; split <;> omega
  simp only [e,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,cost]

theorem close_coord (B : Matrix V V K) (t J : Finset V) :
    Shows (slide B * turn K t * graph J 0) ∅ ↔ Reg B (J ∆ t) := by
  rw [Matrix.mul_assoc,← ((turn_coord K t J).map (slide B)).test,slide_shows]

namespace Table
open Bundle

def terminal (K : Type) [Field K] (q : V → ℤ) : Table V K where
  legal J := J = ∅
  fee _ := 0
  q := q
  map := 1

theorem terminal_exact (K : Type) [Field K] (q : V → ℤ) :
    (terminal K q).Exact ∅ (graph ∅ 0) := by
  simpa [Exact,state,cap,terminal,score_eq,cost] using (coord_layer (K := K) ∅ q)

theorem terminal_good (K : Type) [Field K] (q : V → ℤ) (i : V) (s : ∀ j, j = i) :
    (terminal K q).Good i := by
  have e := terminal_exact K q
  have y := vertical_ray K i
  refine ⟨Ordinary.of_count (Preserves.one _) ?_ ?_,⟨?_,?_,?_⟩⟩
  · rintro _ rfl; exact Layer.under e
  · rintro _ rfl; simp
  · rintro _ ⟨_,_,z⟩; exact z.plane
  · rintro _ ⟨_,rfl,z⟩; exact ⟨_,y.same (Layer.unique e z)⟩
  · intro r n
    exact ⟨_,⟨_,rfl,e⟩,y.tests.mpr (by
      rw [Star.dot_unit]
      intro u; exact n (funext fun j => (congrArg r (s j)).trans u))⟩

def close (S : Table V K) (t : Finset V) (B : Matrix V V K) : Table V K where
  legal := S.legal
  fee J := S.fee J - cost S.q t
  q := flipPrice S.q t
  map := slide B * turn K t * S.map

theorem close_cap (S : Table V K) (t : Finset V) (B : Matrix V V K) (J : Finset V) :
    (S.close t B).cap J = S.cap J := by
  simp only [close,cap,flip_sum]; omega

theorem close_state (S : Table V K) (t : Finset V) (B : Matrix V V K) (J : Finset V) :
    (S.close t B).state J = slide B * turn K t * S.state J := Matrix.mul_assoc ..

structure Root (S : Table V K) (t : Finset V) (B : Matrix V V K) : Prop where
  safe : S.Safe
  alt : Alt B
  valid : Respects (-flipPrice S.q t) (flipPrice S.q t) B

namespace Root
variable {S : Table V K} (m : Root S t B)
include m

theorem preserves : Preserves (flipPrice S.q t) S.q (slide B * turn K t) :=
  (slide_preserves m.alt m.valid).mul (turn_preserves ..)

theorem bound (j : S.legal J) : Under ((S.close t B).state J) (flipPrice S.q t) (S.cap J) := by
  rw [close_state]
  exact (m.safe.bound J j).map (m.safe.plane _) m.preserves

theorem lower (j : S.legal J) (w : Shows ((S.close t B).state J) ∅) : cost S.q t ≤ S.fee J := by
  have e := m.bound j ∅ w
  rw [score_eq,flip_sum,cap,show cost (flipPrice S.q t) ∅ = 0 from sum_empty] at e; omega

theorem exact (j : S.legal J) :
    Shows ((S.close t B).state J) ∅ ∧ S.fee J = cost S.q t ↔
    ∃ P, S.Exact J P ∧ Shows (slide (tight (flipPrice S.q t) B) * turn K t * P) ∅ := by
  obtain ⟨w,P,e⟩ := (m.safe.plane J).layer_exists S.q
  have f := e.map m.preserves
  rw [(slide_preserves m.alt m.valid).filtered.lead_mul (turn_preserves K S.q t).filtered,
    lead_slide,turn_weight] at f
  constructor
  · rintro ⟨showAt,u⟩
    rw [close_state] at showAt
    have v := f.under _ showAt
    obtain ⟨D,k,y⟩ := e.achieved
    have b := m.safe.bound _ j D k.showAt
    have r : score (flipPrice S.q t) ∅ = S.cap J := by
      rw [score_eq,cap,flip_sum,u,show cost (flipPrice S.q t) ∅ = 0 from sum_empty]; omega
    have z : w = S.cap J := by rw [r] at v; omega
    rw [z] at e f
    exact ⟨_,e,(f.test _).mpr ⟨showAt,r⟩⟩
  · rintro ⟨R,g,z⟩
    have y := Layer.map g m.preserves
    rw [(slide_preserves m.alt m.valid).filtered.lead_mul (turn_preserves K S.q t).filtered,
      lead_slide,turn_weight] at y
    obtain ⟨x,u⟩ := (y.test _).mp z
    rw [score_eq,cap,flip_sum,show cost (flipPrice S.q t) ∅ = 0 from sum_empty] at u
    exact ⟨by rw [close_state]; exact x,by omega⟩

end Root
end Table
end FastLDMI.Polar
