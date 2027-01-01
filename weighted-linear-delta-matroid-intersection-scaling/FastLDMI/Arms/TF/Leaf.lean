import FastLDMI.Arms.TF.Engine

/-! # The one-pair circuit -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}

open Scalar

def leafBook (A : Site V K) (i : V) : Book V K 1 :=
  ⟨fun _ => Star.unitVec K i - A.normal i • A.base,fun _ => A.zone⟩

def leaf (A : Site V K) (i : V) : Engine V K :=
  ⟨1,fun r => ⟨[r i - A.normal i * r A.pivot],
      steps [.read,.read,.read,.read,.read,.read,.mul,.add,.write,.write]⟩,
    fun _ q t => q = [A.pivot,i] ∧ t = steps [.read,.read,.write,.write,.write]⟩

structure Small (h : V → V) (B : Matrix V V K) (A : Site V K) (i : V) : Prop where
  clean : Clean h B A.zone
  active : A.Active h B
  pair : A.zone = {A.pivot,i}
  away : i ≠ A.pivot

namespace Small
variable {i : V}

theorem size (p : Small h B A i) : A.zone.card = 2 := by
  rw [p.pair,card_insert_of_notMem (by simpa using p.away.symm),card_singleton]

theorem cross (p : Small h B A i) : A.off r ↔ r ⬝ᵥ (leafBook A i).arm 0 = 0 := by
  simp only [leafBook,dotProduct_sub,dotProduct_smul,Site.base,Star.dot_unit,smul_eq_mul,
    sub_eq_zero,mul_comm (A.normal i)]
  refine ⟨fun m => m _ (by rw [p.pair];simp),fun z j n => ?_⟩
  rw [p.pair,mem_insert,mem_singleton] at n
  rcases n with rfl|rfl
  · rw [p.active.one,mul_one]
  exact z

theorem rule (p : Small h B A i) : (leafBook A i).Rule h B A := by
  refine ⟨p.clean,p.active,by rw [p.size];decide,?_,?_⟩
  · intro r z w
    exact (p.active.iff p.clean Subset.rfl r).mp w (p.cross.mpr (z 0))
  intro r j z
  have f : ¬ A.off r := fun a => z.2 (p.cross.mp a)
  obtain ⟨t,m,w,k⟩ := p.active.power _ f
  have g := w.even p.clean.binary
  have n := card_pos.mpr (nonempty_of_test k)
  have y : t = A.zone := eq_of_subset_of_card_le m (by rw [p.size];omega)
  subst t
  exact ⟨⟨⟨Subset.rfl,w,nonempty_of_test k⟩,k⟩,
    fun _ l h => Subset.antisymm l h.1.sub⟩

theorem good (p : Small h B A i) : Good (leaf A i) (leafBook A i) 100 := by
  refine ⟨rfl,fun r => ?_,fun _ => by simp [leaf,steps],fun _ => ⟨_,_,rfl,rfl⟩,?_⟩
  · simp [leaf,leafBook,dotProduct_sub,dotProduct_smul,Site.base]
  rintro k q t ⟨rfl,rfl⟩
  simp [leafBook,p.pair,p.away.symm,steps]

end Small
end FastLDMI.Arms.TF

/-! # Reading the two stored addresses of a single pair -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {n m l o c : ℕ}
    {F : Book V K m} {E : Engine V K} {U : List (Entry V K)}
    {P L R : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {d : Fin n → Finset V}
    {a b w : Finset (Fin n)} {i j : Fin n} {C : Board (Fin n) K}

open Scalar

inductive Tiny (A : Site V K) : Engine V K → ℕ → Prop
  | read {i j : V} : A.zone.toList = [i,j] →
      Tiny A (leaf A (if i = A.pivot then j else i))
        (steps [.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.write,.write,.write])

theorem tiny_size (a : A.Active h B) (p : Clean h B A.zone)
    (z : A.zone.card ≤ 2) : A.zone.card = 2 := by
  have b := p.whole.even p.binary
  have n := card_pos.mpr (show A.zone.Nonempty from ⟨_,a.mem⟩)
  omega

theorem tiny_exists (a : A.Active h B) (p : Clean h B A.zone)
    (z : A.zone.card ≤ 2) : ∃ E t, Tiny A E t := by
  have y : A.zone.toList.length = 2 := by rw [length_toList,tiny_size a p z]
  obtain ⟨i,j,e⟩ := List.length_eq_two.mp y
  exact ⟨_,_,.read e⟩

theorem Tiny.output (a : A.Active h B) (p : Clean h B A.zone) (q : Tiny A E m) :
    A.zone.card = 2 ∧ m ≤ 100 ∧
    ∃ F : Book V K 1, F.Rule h B A ∧ Good E F 100 := by
  cases q with
  | @read i j e =>
    have r : A.zone = {i,j} := by simpa using congrArg List.toFinset e
    have n : i ≠ j := by
      have y := nodup_toList A.zone
      simpa [e] using y
    have m : A.pivot = i ∨ A.pivot = j := by simpa [r] using a.mem
    have b : Small h B A (if i = A.pivot then j else i) := by
      rcases m with eq|eq
      · rw [if_pos eq.symm]
        exact ⟨p,a,by rw [eq,r],by rw [eq];exact n.symm⟩
      rw [if_neg (by rw [eq];exact n)]
      exact ⟨p,a,by rw [eq,r,pair_comm],by rw [eq];exact n⟩
    exact ⟨b.size,by decide,_,b.rule,b.good⟩

end FastLDMI.Arms.TF
