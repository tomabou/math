import FastLDMI.Tier.Graph
import FastLDMI.Tier.Scope
import FastLDMI.Tier.Face

/-!
# Root queries with a possibly singular saved origin

Unlike a physical matrix at a regular support, a held forest can carry
an arbitrary sequence of exchanges on its sealed parts. Its orientation
is measured by saved bits and its fees include a constant. Both disappear
when comparing two valid lifts of the compressed origin.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Numeric Scaling
noncomputable section

variable {T I G K V : Type} [Fintype T] [Fintype I] [Fintype G]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [Field K]
    {A : Mat (Axes T I) K} {F : Polar.Layout T I G K}
    {t U : Finset T} {o d : Finset I} {p : T → ℤ} {w b : I → ℤ}
    {r : Record I} {x : Face T I K} {B : Tree T V}

def target (U : Finset T) (r : Record I) : Finset (Axes T I) :=
  axes (univ \ U) r.saved

def totalMap (F : Polar.Layout T I G K) (t : Finset T) :=
  slide F.B * (F.collection t).map

structure Model (A : Mat (Axes T I) K) (F : Polar.Layout T I G K)
    (r : Record I) (U : Finset T) (p : T → ℤ) (w : I → ℤ) : Prop where
  isolated : Port.Isolated Sum.inl U (Port.hub F.heads)
  full : ∀ t, t ⊆ U → ∀ i, (F.tables t i).Good (F.heads i)
  safe : ∀ t, t ⊆ U → (F.collection t).Root (t.image Sum.inl) F.B
  graph : ∀ t, t ⊆ U → Represents (totalMap F t) (Matrix.of A) (target U r)
  commute : ∀ t, t ⊆ U → turn K (t.image Sum.inl) * (F.collection t).map =
      (F.collection t).map * turn K (t.image Sum.inl)
  legal : ∀ t, t ⊆ U → ∀ J, (F.collection t).legal J ↔ ∃ d, J = axes ∅ d
  pairs : ∀ t, t ⊆ U → ∀ d, (F.collection t).fee (axes ∅ d) =
      2 * ∑ i ∈ d, change r.saved w i - r.offset
  singles : ∀ t, t ⊆ U → ∀ i ∈ t, (F.collection t).q (inl i) = 2 * p i
  prices : ∀ t, t ⊆ U → flipPrice (F.collection t).q (t.image Sum.inl) = F.q

def Given (F : Polar.Layout T I G K)
    (t : Finset T) (J : Finset (Axes T I)) :=
  (F.collection t).legal J ∧
    Shows (((F.collection t).close (t.image inl) F.B).state J) ∅ ∧
    (F.collection t).fee J = cost (F.collection t).q (t.image inl)

def reachable (A : Mat (Axes T I) K) (r : Record I) (U t : Finset T)
    (p : T → ℤ) (w : I → ℤ) (o : Finset I) :=
  realization A (U \ t) o ∧
    2*total w o = 2*total w r.saved + r.offset + 2*(∑ i ∈ t, p i)

namespace Model
variable (z : Model A F r U p w)
include z

theorem test (a : t ⊆ U) (d : Finset I) :
    Shows (((F.collection t).close (t.image inl) F.B).state (axes ∅ d)) ∅ ↔
    realization A (U \ t) (r.saved ∆ d) := by
  have g := z.graph t a
  unfold totalMap at g
  rw [Table.close_state,Table.state,← Matrix.mul_assoc,
    Matrix.mul_assoc (slide F.B) (turn K _) _,z.commute t a,← Matrix.mul_assoc,
    Matrix.mul_assoc (slide F.B * _),← ((turn_coord K _ _).map _).test,
    g.test,Polar.Layout.support]
  have e : target U r ∆ axes t d = axes (univ \ (U \ t)) (r.saved ∆ d) := by
    ext i
    rcases i with i|(i|i) <;> simp only [target,mem_symmDiff,mem_first,mem_second,mem_terminal] <;> grind
  rw [e]
  rfl

theorem amount (a : t ⊆ U) :
    cost (F.collection t).q (t.image inl) = 2 * ∑ i ∈ t, p i := by
  rw [cost,sum_image Sum.inl_injective.injOn,mul_sum]
  exact sum_congr rfl (z.singles t a)

theorem given (a : t ⊆ U) (d : Finset I) :
    Given F t (axes ∅ d) ↔ reachable A r U t p w (r.saved ∆ d) := by
  rw [Given,z.test a,z.pairs _ a d,z.amount a,sum_change,reachable]
  have j := (z.legal _ a _).mpr ⟨d,rfl⟩
  simp only [j,true_and,total]
  exact and_congr_right fun _ => by omega

theorem reach (a : t ⊆ U) :
    (∃ J, Given F t J) ↔ ∃ o, reachable A r U t p w o := by
  constructor
  · rintro ⟨J,g⟩
    obtain ⟨d,rfl⟩ := (z.legal _ a J).mp g.1
    exact ⟨_,(z.given a d).mp g⟩
  rintro ⟨o,u⟩
  refine ⟨_,(z.given a (r.saved ∆ o)).mpr ?_⟩
  rwa [xor_cancel]

theorem exposed (a : t ⊆ U) :
    (∃ J, Given F t J) ↔ ∃ d, Reg F.table (axes t d) := by
  have iso : Port.Isolated Sum.inl t (Port.hub F.heads) := by
    obtain ⟨j,u,v⟩ := z.isolated
    exact ⟨j.mono a,fun i h => u _ (a h),fun i h => v _ (a h)⟩
  have y := z.safe t a
  have q := Table.at_root (z.full t a)
    ((slide_iso (tight_alt y.alt (flipPrice (F.collection t).q (t.image inl)))).mul
      (turn_iso K (t.image inl)))
  simp only [close_coord] at q
  rw [z.prices _ a] at q
  have x : (∃ d, Reg F.table (axes t d)) ↔
      ∃ d, Port.Distinct (Port.hub F.heads) d ∧
        Reg (tight F.q F.B) (Port.spread (Port.hub F.heads) d ∆ t.image inl) :=
    exists_congr fun d => iso.reg _ d
  rw [x,← q,← z.prices t a]
  constructor
  · rintro ⟨J,j,e,f⟩
    obtain ⟨P,k,v⟩ := (y.exact j).mp ⟨e,f⟩
    exact ⟨_,⟨J,j,k⟩,v⟩
  rintro ⟨P,⟨J,j,k⟩,v⟩
  exact ⟨J,j,(y.exact j).mpr ⟨_,k,v⟩⟩

end Model

end
end FastLDMI.Tier
