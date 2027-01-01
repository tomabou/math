import FastLDMI.Forest.Copy
import FastLDMI.Core.Prices

/-!
# Terminal-set interface to the physical exchange chart

The copied matrix below is independent of the chosen terminal set.
Each terminal can therefore be selected or omitted by one search.
The physical prices are doubled to permit integral movements.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Polar
open Table Port
variable {T I G K : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
  [Fintype G] [DecidableEq G] [Field K]

abbrev Labels (T I : Type) := Axes T I
abbrev Jobs (T I : Type) := Axes T (Labels T I)

structure Layout (T I G K : Type) where
  group : Labels T I → G
  heads : Heads group
  tables : Finset T → Tables group K
  q : Labels T I → ℤ
  B : Matrix (Labels T I) (Labels T I) K

namespace Layout

variable (F : Layout T I G K)

def collection (t : Finset T) := Table.join F.group (F.tables t)

def table : Matrix (Jobs T I) (Jobs T I) K :=
  copy Sum.inl (hub F.heads) (tight F.q F.B)

structure Models (S : Chart T I K) : Prop where
  contact : Alt F.B
  isolated : Isolated Sum.inl S.live (hub F.heads)
  full : ∀ t, t ⊆ S.live → ∀ i, (F.tables t i).Good (F.heads i)
  realization : ∀ t, t ⊆ S.live →
    Physical (F.collection t) (t.image Sum.inl) F.B (Matrix.of S.mat)
  legal : ∀ t, t ⊆ S.live → ∀ J, (F.collection t).legal J ↔ ∃ d, J = axes ∅ d
  pairs : ∀ t, t ⊆ S.live → ∀ d, (F.collection t).fee (axes ∅ d) = 2 * ∑ i ∈ d, S.fee i
  singles : ∀ t, t ⊆ S.live → ∀ i ∈ t, (F.collection t).q (inl i) = 2 * S.price i
  prices : ∀ t, t ⊆ S.live → flipPrice (F.collection t).q (t.image Sum.inl) = F.q

variable {F} {S : Chart T I K} {t : Finset T} {d : Finset I}

theorem support (t : Finset T) (d : Finset I) :
    (axes ∅ d : Finset (Labels T I)) ∆ t.image Sum.inl = axes t d := by
  ext i
  rcases i with i|(i|i) <;> simp [mem_symmDiff]

namespace Models
variable (m : F.Models S)
include m

theorem alt : Alt F.table := by
  have z := tight_alt m.contact F.q
  exact ⟨fun _ => z.diag _,fun _ _ => z.skew _ _⟩

theorem amount (h : t ⊆ S.live) :
    cost (F.collection t).q (t.image Sum.inl) = 2 * ∑ i ∈ t, S.price i := by
  rw [cost,sum_image Sum.inl_injective.injOn,mul_sum]
  exact sum_congr rfl (m.singles t h)

theorem nonneg : S.nonneg := by
  rintro t d ⟨e,u⟩
  have t₀ := ((m.legal t e _).mpr ⟨d,rfl⟩)
  have b := (m.realization t e).bound t₀ (by rw [support]; exact u)
  rw [m.pairs t e,m.amount e] at b
  exact sub_nonneg.mpr (by omega)

theorem equality (h : t ⊆ S.live) :
    (∃ d, S.tight t d) ↔ ∃ d, Reg F.table (axes t d) := by
  have z : Isolated Sum.inl t (hub F.heads) := by
    obtain ⟨j,x,y⟩ := m.isolated
    exact ⟨j.mono h,fun i e => x i (h e),fun i e => y i (h e)⟩
  have b := copy_test (m.full t h) (m.realization t h) z
  change (∃ J, (F.collection t).legal J ∧ Reg (Matrix.of S.mat) (J ∆ t.image Sum.inl) ∧
    (F.collection t).fee J = cost (F.collection t).q (t.image Sum.inl)) ↔
    ∃ d, Reg (copy Sum.inl (hub F.heads)
      (tight (flipPrice (F.collection t).q (t.image Sum.inl)) F.B)) (axes t d) at b
  rw [m.prices t h,m.amount h] at b
  rw [table,← b]
  constructor
  · rintro ⟨d,⟨_,p⟩,j⟩
    refine ⟨_,(m.legal t h _).mpr ⟨d,rfl⟩,by rw [support]; exact p,?_⟩
    rw [m.pairs t h]; have w := sub_eq_zero.mp j
    omega
  · rintro ⟨J,j,p,u⟩
    obtain ⟨d,rfl⟩ := (m.legal t h J).mp j
    rw [support] at p
    rw [m.pairs t h] at u
    exact ⟨d,⟨h,p⟩,sub_eq_zero.mpr (by omega)⟩

theorem stopped :
    S.stopped ↔ ∀ t, t ⊆ S.live → ∀ d, Reg F.table (axes t d) → t.card ≠ 2 := by
  constructor
  · intro s t h d e
    obtain ⟨f,k⟩ := (m.equality h).mpr ⟨d,e⟩
    exact s _ _ k
  · intro s t d y
    obtain ⟨f,k⟩ := (m.equality y.1.1).mp ⟨d,y⟩
    exact s _ y.1.1 f k

end Models
end Layout
end FastLDMI.Polar
