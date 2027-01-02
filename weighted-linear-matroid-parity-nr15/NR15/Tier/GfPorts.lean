import NR15.Tier.GbLayout
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}

open Rescan.Period Rescan.Period.Partition Finset Phys Wedge Wedge.Recover
open scoped Classical
variable {L D : Set (Fin n)} {part : Rescan.Period.Partition n}

open Skew Matrix
variable {A : Form F (Fin n → F)} {π σ f : Fin n → ℤ}


def stage (q : Rescan.Period.Partition n) (f : Fin n → ℤ) (A : Form F (Fin n → F)) :
    Family F (Fin n) q.Free where
  B := tightMatrix f A
  c := 0
  J i := biv (axis F i.val) (axis F (q.pin i.val))
  form := tight_alt f A
  dir _ := ⟨_,_,rfl⟩

def ports (q : Rescan.Period.Partition n) (f : Fin n → ℤ) (A : Form F (Fin n → F)) :
    Hubs (stage q f A) q.Tops where
  ofAxis := q.name
  hub := Subtype.val
  tip := Subtype.val
  own i := Subtype.ext i.property
  diff i := Ne.symm i.property
  cover i := by
    by_cases z : q.pin i = i
    · exact Or.inl z.symm
    · exact Or.inr ⟨⟨i,z⟩,rfl⟩
  exists_tip j := by
    obtain ⟨i,e,v⟩ := q.second j.val j.property
    exact ⟨⟨i,by rw [e];exact v.symm⟩,Subtype.ext e⟩
  direction _ := rfl

namespace Layout
variable (s : Layout u t part)
include s

theorem label_eq (a b : Fin n) :
    (ports part f A).ofAxis a = (ports part f A).ofAxis b ↔ mark u t a = mark u t b := by
  rw [s.labels,s.labels,Fin.val_inj]
  exact Subtype.ext_iff

theorem leader (r : part.Tops) (e : r ∈ part.active L) :
    r.val ∈ leaders u t L :=
  ⟨e,(s.labels _).trans (congrArg Fin.val r.property)⟩

theorem inside (r : Whole u t L) (i : Fin n) :
    (ports part f A).ofAxis i ∈ part.active L ↔ i ∈ L := r.fiber s i

theorem support (r : Whole u t L) :
    {i | (ports part f A).ofAxis i ∈ part.active L} = L := Set.ext (s.inside r)

theorem strand (r : part.Tops) :
    {i | (ports part f A).ofAxis i = r} = cell u t r.val := by
  rw [s.zone]
  ext i
  exact Subtype.ext_iff

theorem thin : (ports part f A).Slim (color u) := by
  intro k w
  obtain ⟨p,q,f⟩ := s.slender k.val k.property (fun i h => w _ (Subtype.ext h))
  exact ⟨p,q,fun i h => f _ (congrArg Subtype.val h)⟩

end Layout

theorem recorded (g : Legal f σ A) (off : ∀ i ∉ L, A.val (axis F i) = 0)
    (v : ∀ i ∈ L, voice u i = σ i) : Graded (tightMatrix f A) (color u) Bool.not := by
  intro i j d
  have k : A.val (axis F i) (axis F j) ≠ 0 := by
    intro y;apply d;simp [tightMatrix,y]
  have e : i ∈ L := by
    by_contra h
    exact k (by rw [off _ h];rfl)
  have a : j ∈ L := by
    by_contra h
    exact k (by rw [A.skew,off _ h];simp)
  have b := (g _ _ k).2
  rw [←v _ e,←v _ a] at b
  revert b
  unfold voice signs
  cases color u i <;> cases color u j <;> decide

theorem no_inside (s : Layout u t part) (off : ∀ i ∉ L, A.val (axis F i) = 0)
    (inside : ∀ i ∈ L, ∀ j ∈ L, mark u t i = mark u t j → A.val (axis F i) (axis F j) = 0) :
    (ports part f A).NoInside (tightMatrix f A) := by
  intro i j d
  have k : A.val (axis F i) (axis F j) = 0 := by
    by_cases e : i ∈ L
    · by_cases b : j ∈ L
      · exact inside _ e _ b ((s.label_eq _ _).mp d)
      · rw [A.skew,off _ b];simp
    · rw [off _ e];rfl
  simp [tightMatrix,k]

end NR53.Recovery.Mid.Fir

