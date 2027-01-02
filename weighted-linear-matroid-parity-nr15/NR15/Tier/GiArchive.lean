import NR15.Tier.GgCloth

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

open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
variable [DecidableEq F] {h : Plan n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
namespace Context
variable (c : Context h t part L P A₀ Θ d₀)
include c

theorem chart (m : Fold u t L a) :
    Packing.Archive (ports part f A) (part.active L) (payline u t) (color u)
      (cards u t (run u t)) := by
  have z (i : Fin n) : i.val < u.1.1 := by rw [h.width];exact i.isLt
  refine ⟨?_,?_,?_,?_,c.layout.thin,Subtype.val_injective⟩
  · intro i
    rw [cards,tab_in _ _ (z i)]
    exact c.layout.labels _
  · intro i
    rw [cards,tab_in _ _ (z i)]
    exact (m.area _).trans (c.layout.inside c.whole _).symm
  · intro i
    rw [cards,tab_in _ _ (z i)]
    rfl
  · intro i
    simp only [Packing.costAt,cards,tab_in _ _ (z i),Bool.false_eq_true,ite_false]
    rfl

omit c in
theorem read_older (h : Plan n u) (d : t ≤ u.1.2.1) {i j : Fin n}
    (e : mark u t i ≠ mark u t j) (s : ℕ) (y : s < t) :
    ¬ ((orderTag n u.1.2).zone s i ∧ (orderTag n u.1.2).zone s j) :=
  fun q => e (h.same (w:=⟨s,y.trans_le d⟩) (in_field.mpr q.1) (in_field.mpr q.2) y d)

omit c in
theorem matrix {root : Fin n → Fin n} (h : Plan n u)
    (old : recall root u.1.2 (color u) u.2.2.2.2 t L A)
    (d : t ≤ u.1.2.1) (same : ∀ i ∈ L, ∀ j ∈ L, root i = root j → mark u t i = mark u t j)
    {i j : Fin n} (e : i ∈ L) (b : j ∈ L)
    (ne : mark u t i ≠ mark u t j) (s : color u i = true) (y : color u j = false) :
    u.2.2.2.2 i.val j.val = A.val (axis F i) (axis F j) :=
  old i e s j b y (fun eq => ne (same _ e _ b eq)) (read_older h d ne)

theorem contact {root : Fin n → Fin n}
    (old : recall root u.1.2 (color u) u.2.2.2.2 t L A)
    (d : t ≤ u.1.2.1) (same : ∀ i ∈ L, ∀ j ∈ L, root i = root j → mark u t i = mark u t j)
    (r : Matches u t L f σ) :
    ∀ i j, (ports part f A).ofAxis i ∈ part.active L →
      (ports part f A).ofAxis j ∈ part.active L →
      (ports part f A).ofAxis i ≠ (ports part f A).ofAxis j →
      color u i = true → color u j = false →
      (if payline u t i + payline u t j = 0 then u.2.2.2.2 i.val j.val else 0) =
        tightMatrix f A i j := by
  intro i j e s v l q
  have y := (c.layout.inside c.whole _).mp e
  have z := (c.layout.inside c.whole _).mp s
  rw [matrix h old d same y z (fun d => v ((c.layout.label_eq _ _).mpr d)) l q,
    (r _ y).1,(r _ z).1]
  rfl

omit c in
theorem col_read (h : Plan n u) (m : Fold u t L a) (e : t < u.1.2.1)
    (r : Matches u t L f σ) (y : (orderTag n u.1.2).col t = v) :
    ∀ i ∈ L, column u t (run u t) i.val = atPrice f a v i := by
  intro i p
  have b : i.val < u.1.1 := by rw [h.width];exact i.isLt
  have j : u.1.2.2.2 t i.val = v i := by
    rw [← y]
    exact (rectangle_in _ e i.isLt).symm
  rw [column,tab_in _ _ b,m.pin,atPrice,j]
  change (if payline u t a = payline u t i then v i else (0:F)) = _
  rw [(r _ m.live).1,(r _ p).1]

omit c in
theorem col_color (m : Fold u t L a) (r : Matches u t L f σ)
    (allow : Allowed f σ a v) (small : ∀ i ∉ L, v i = 0) :
    ∀ i, atPrice f a v i ≠ 0 → color u i = color u a := by
  intro i y
  have z : v i ≠ 0 := by intro q;apply y;simp [atPrice,q]
  have d := (allow i z).2
  have e : i ∈ L := by by_contra k;exact z (small _ k)
  rw [←(r _ m.live).2,←(r _ e).2] at d
  revert d
  unfold voice signs
  cases color u i <;> cases color u a <;> decide

end Context
end NR53.Recovery.Mid.Fir

