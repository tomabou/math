import FastLDMI.Window.Recode.Side

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Recode
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

variable {V U E K : Type} [Fintype V] [Fintype U] [Fintype E]
  [DecidableEq V] [DecidableEq U] [DecidableEq E] [Field K]
  {C : V → Prop} {D : U → Prop} {e : U → V} {g : V → U} {j : E → U}
  {P : Input V K} {Q : Input U K} {L M R J : Matrix V V K} {h i : V}
  {f : V → K} {q : V → ℤ} {l : ℤ} {b : Bed V K} {x : Store V K}
  {a : V → Twig V K} {t : Twig V K} {n : ℕ}

open Tier.Sectional
variable {A B : Matrix U U K} {T : Matrix V V K} {k : V}

variable {y z : Store V K} {N : Matrix V V K} {H : V → Prop}

theorem Sealed.other (s : Sealed C x) : Sealed (also C) x :=
  fun i => not_congr (s i)

theorem Sealed.part (s : Sealed C x) : PartOf x.m All C :=
  ⟨fun _ _ => trivial,fun i j _ _ z w => (s j).mp (z ▸ (s i).mpr w)⟩

theorem Ready.trim (u : Ready P All n x L) (s : Sealed C x) : Ready P C n x L :=
  let h := small u.forest u.normal s.part
  ⟨h.1,h.2⟩

theorem Ready.border (u : Ready P All n x L) (s : Sealed C x) : Borderless C L :=
  fun i j h => (s i).symm.trans ((u.forest.block _ _ trivial trivial h) ▸ s j)

theorem Ready.contact (u : Ready P C n x L) (s : Borderless C L) (w : IsUnit L.det)
    (a : C i) (b : C k) : x.B i k = Polar.exterior x.m L P.mat i k := by
  classical
  have q := u.forest.contact (Arbor.Span.subtype C)
  rw [←sub_exterior s w (Arbor.Span.subtype C)] at q
  exact congrFun (congrFun q ⟨i,a⟩) ⟨k,b⟩

theorem unite (u : Ready P C n x L) (v : Ready P (also C) n x L)
    (s : Borderless C L) (w : IsUnit L.det)
    (b : ∀ i j, ¬(C i ↔ C j) → x.B i j = Table.inBasis L (-P.mat) i j)
    (p : ∀ i j, x.B i j ≠ 0 → -x.q i ≤ x.q j) :
    Ready P All n x L := by
  have t : Sealed C x := fun i => ⟨fun h => by by_contra k;exact v.forest.internal k h,
    fun h => u.forest.internal h⟩
  have h (i j) (n : ¬(C i ↔ C j)) : x.m i ≠ x.m j := by
    intro l;exact n ((t i).symm.trans (by rw [l,t j]))
  have a : x.B = Polar.exterior x.m L P.mat := by
    ext i j
    by_cases y : C i ↔ C j
    · by_cases d : C i
      · exact u.contact s w d (y.mp d)
      exact v.contact (fun _ _ t => not_congr (s t)) w d (mt y.mpr d)
    rw [b _ _ y,Polar.exterior,Matrix.of_apply,if_neg (h i j y)]
  refine ⟨⟨⟨?_,?_,?_,fun i j _ _ => p i j,?_⟩,?_⟩,?_⟩
  · intro i _
    by_cases q : C i
    · exact u.forest.fixed _ q
    exact v.forest.fixed _ q
  · intro i _
    by_cases q : C i
    · rw [←t.part.region_eq q];exact u.forest.faces _ q
    rw [←t.other.part.region_eq q];exact v.forest.faces _ q
  · intro i j _ _ k
    by_cases q : C i
    · exact u.forest.block _ _ q ((s k).mp q) k
    exact v.forest.block _ _ q (mt (s k).mpr q) k
  · intro W _ _ e d
    rw [a]
    exact sub_exterior (fun _ _ _ => Iff.rfl) w d
  · intro i _
    by_cases q : C i
    · rw [←t.part.region_eq q];exact u.forest.stored _ q
    rw [←t.other.part.region_eq q];exact v.forest.stored _ q
  intro i _
  by_cases q : C i
  · rw [←t.part.region_eq q];exact u.normal _ q
  rw [←t.other.part.region_eq q];exact v.normal _ q

end Recode

end
end FastLDMI.Gliding
