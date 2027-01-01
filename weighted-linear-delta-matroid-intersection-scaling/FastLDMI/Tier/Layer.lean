import FastLDMI.Tier.Placement

/-!
# Exact contact tests at intermediate prices

The singleton prices may be odd inside a numerical unit move. A
compressed state can also have a singular orientation. The following
comparison uses only the original graph and the current stored bits.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor Motion Port
noncomputable section

variable {V U K : Type} [Field K] [Fintype V] [DecidableEq V]
  {P : Book V K} {Y : Bin V K} {B : Matrix V V K} {D J t : Finset V} {i j : V}
  {M : Polar.Change V K}
  {x : Bed V K} {q : V → ℤ}

structure Layer (P : Book V K) (x : Bed V K) (M : Polar.Change V K)
    (B : Matrix V V K) (D : Finset V) : Prop where
  sheet : Sheet P All x M
  orient : Represents (slide x.B * M) B D

def charges (P : Book V K) (J : Finset V) := cost P.pay J - ∑ i, P.offset i

def hit (P : Book V K) (B : Matrix V V K) (D t J : Finset V) :=
  P.paired id J ∧ Reg B (D ∆ (J ∆ t))

def tied (P : Book V K) (B : Matrix V V K) (D t : Finset V) (q : V → ℤ) :=
  ∃ J, hit P B D t J ∧ charges P J = -cost q t

namespace Layer

variable (a : Layer P x M B D) (s : Singles P.toInput t)
include a

theorem legal (t J : Finset V) :
    (assembly P x M t).legal J ↔ P.paired id J := by
  rw [a.sheet.equation]; rfl

theorem bill (t J : Finset V) :
    (assembly P x M t).fee J = charges P J := by
  rw [a.sheet.equation]; rfl

theorem amount (t : Finset V) : cost (assembly P x M t).q t = -cost x.q t := by
  rw [a.sheet.equation]
  change ∑ i ∈ t, flipPrice x.q t i = -∑ i ∈ t, x.q i
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun _ h => if_pos h

include s

theorem isolated : Isolated id t x.m := by
  have f := fun i h => a.sheet.single (i := i) trivial (s i h)
  exact ⟨fun _ _ _ _ y => y,f,
    fun i h j e => a.sheet.isolated trivial (s i h) trivial (e.trans (f i h).symm)⟩

theorem test (J : Finset V) :
    Shows (((assembly P x M t).close t x.B).state J) ∅ ↔ Reg B (D ∆ (J ∆ t)) := by
  rw [Table.close_state,Table.state,← Matrix.mul_assoc,Matrix.mul_assoc (slide x.B) (turn K t) _,
    a.sheet.commutes s,← Matrix.mul_assoc,Matrix.mul_assoc (slide x.B * _),
    ← ((turn_coord K t J).map _).test,a.sheet.map]
  exact a.orient.test _

theorem lower (j : hit P B D t J) : -cost x.q t ≤ charges P J := by
  rw [← a.amount t,← a.bill t J]
  exact (a.sheet.safe s).lower ((a.legal t _).mpr j.1) ((a.test s _).mpr j.2)

theorem equality :
    tied P B D t x.q ↔
      ∃ d, Distinct x.m d ∧ Reg (tight x.q x.B) (spread x.m d ∪ t) := by
  let S := assembly P x M t
  have w := a.sheet.safe s
  have e := Table.at_root (a.sheet.full s)
    ((slide_iso (tight_alt w.alt (flipPrice S.q t))).mul (turn_iso K t))
  simp only [close_coord,Sheet.hub] at e
  have u : flipPrice S.q t = x.q := flip_twice ..
  have b : (∃ d, Distinct x.m d ∧ Reg (tight x.q x.B) (spread x.m d ∪ t)) ↔
      ∃ d, Distinct x.m d ∧ Reg (tight (flipPrice S.q t) x.B) (spread x.m d ∆ t) := by
    rw [u]
    refine exists_congr fun d => and_congr_right fun z => ?_
    have k := (a.isolated s).disjoint z
    rw [image_id] at k
    rw [symmDiff_eq_union k]
  rw [b,← e,tied,← a.amount t]
  constructor
  · rintro ⟨J,⟨j,r⟩,q⟩
    have k := (a.legal t _).mpr j
    obtain ⟨U,g,o⟩ := (w.exact k).mp ⟨(a.test s _).mpr r,(a.bill t _).trans q⟩
    exact ⟨U,⟨J,k,g⟩,o⟩
  rintro ⟨U,⟨J,j,g⟩,o⟩
  have y := (w.exact j).mpr ⟨U,g,o⟩
  exact ⟨J,⟨(a.legal t _).mp j,(a.test s _).mp y.1⟩,(a.bill t _).symm.trans y.2⟩

theorem pivotable (i : V) :
    Pivotable x.m (tight x.q x.B) t i ↔ i ∈ t ∧
      ∃ j ∈ t, i ≠ j ∧ tied P B D {i,j} x.q := by
  refine and_congr_right fun p => exists_congr fun j => and_congr_right fun r =>
    and_congr_right fun _ => (a.equality ?_).symm
  intro k z
  exact s _ ((show ({i,j} : Finset V) ⊆ t by grind) z)

theorem separate {R : Type} {g : V → R} {f : R → R → ℤ}
    (b : Placed g f x) (pos : ∀ i j, g i ≠ g j → 0 < f (g i) (g j))
    (w : tied P B D t x.q) (k : t = {i,j}) : g i = g j := by
  obtain ⟨d,p,r⟩ := (a.equality s).mp w
  have y := (a.isolated s).disjoint p
  rw [image_id,k] at y
  rw [k] at r
  exact same_place (b.price.localize pos) b.fixed (tight_alt (a.sheet.alt (Span.all V)) _) p y r

end Layer

end
end FastLDMI.Tier
