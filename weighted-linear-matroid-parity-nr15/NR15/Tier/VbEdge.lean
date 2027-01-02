import NR15.Tier.VaPaid
/-! The compressed outward edge at a first separation is a reading
of the recovered physical surface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Front NR53.PartialMove NR53.Phys.Bands
open NR15.Tier.Fold NR15.Run Finset Matrix Classical
open NR15.Tier.Market (plant plant_at pay_plant)
variable {F : Type} [Field F] [DecidableEq F]
  {x : Hand F} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n}
  {f : Axis x ↪ Fin n} {K : Grid F} {p : Level.Sound n X} {a : Site x X ρ j f}
  {m s t : ℕ} {q : Fold.Slot X}

open NR53.Skew NR53.Wedge NR53.Packing
open NR53.Phys.Bands.Level
variable {i k : Fin n} {d : ℕ}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Bands.Key n}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}


theorem opposite {h : Fin n → Pile F} {π : Fin n → ℤ}
    {δ : Fin n → ℕ} {pin : Fin n → Fin n}
    (p : Level.Sound n X)
    (r : Active (row X n) (Front.paint n X.1.1) ρ (piles n X))
    (tr : Evolution F (row X n) ρ (Front.paint n X.1.1) h pin π T D g)
    (l : Level.Slice X δ h pin)
    (u : Wave.ink X i) (v : ¬Wave.ink X k) (e : 0 < Level.depth X i.val) :
    boundary X i.val k.val ≤ Level.depth X i.val := by
  induction tr generalizing δ with
  | base _ f =>
    by_contra! t
    have y := (l.common_iff p i k).mp ((l.depth i).trans_lt t)
    have w := (r.equal i k (f i k y) e).symm.trans ((r.label i).mpr (row_iff.mpr u))
    exact v (row_iff.mp ((r.label k).mp w))
  | fresh a _ _ _ ih => exact ih (l.pull p (opening a.fixed a.branch))
  | again a _ _ _ ih => exact ih (l.pull p (opening a.fixed a.branch))
  | reset a _ _ _ ih => exact ih (l.pull p (opening a.fixed a.branch))

theorem apart_end (p : Level.Sound n X)
    (e : boundary X i.val k.val = d+1) (b : d < Level.depth X i.val) :
    Wave.Apart X d i k := by
  have c {d : ℕ} := Level.common_iff (i:=i) (j:=k) (d:=d) p.own p.order
  have w := (c (d:=d)).mpr (e.symm ▸ Nat.lt_succ_self d)
  have m := (Wave.near_iff p).mpr w
  obtain ⟨s,y,z⟩ := w
  have h := (Level.step ((layers p.own p.order d).tree s ⟨_,y⟩) y b).1 k z
  refine ⟨⟨b,h,m.2.2⟩,fun q => ?_⟩
  exact (lt_irrefl _) ((c (d:=d+1)).mp ((Wave.near_iff p).mp ⟨b,h,q⟩) |>.trans_eq e)

theorem edge_end (y : Fold.Full n X K) (u : Wave.ink X i) (w : Wave.Apart X d i k) :
    K i.val k.val = reading X i.val k.val (d+1) := by
  have q := y.inner _ _ _ w.1.1 w.1.2.1 w.1.2.2 w.2
  rw [edgeAt,ite_eq_left u,NR15.Flag.Ordered.Slice.inside,
    NR15.Flag.Ordered.Slice.pileAt,Pile.slice_agrees] at q
  change K i.val k.val = edge (Pile.top (Level.past X d i)).2.2.2 i.val k.val at q
  rw [q,Pile.top,past_data,past_depth,Nat.sub_sub]
  rfl

def contact (x : Hand F) (y : Evidence F) (i k : ℕ) :=
  if Level.depth y.1.1.1 i = 0 then 0 else wave x y i k

theorem contact_at (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M)
    (K : Grid F) (y : Fold.Full n X (Wave.survey X K))
    (u : currentPin n X i = j) (v : currentPin n X k = j)
    (e : Wave.ink X i) (z : ¬Wave.ink X k) :
    contact x (evidence x X K) i.val k.val =
      reading X i.val k.val (boundary X i.val k.val) := by
  have t : 0 < boundary X i.val k.val :=
    ((slice_zero c.sound).common_iff c.sound i k).mpr (u.trans v.symm)
  rw [contact,show Level.depth (evidence x X K).1.1.1 = Level.depth X from rfl]
  by_cases l : Level.depth X i.val = 0
  · have q := bound_contact c.sound k i
    rw [symmetric c.sound k i,l] at q
    rw [ite_eq_left l,show boundary X i.val k.val = 1 by omega,c.clean i l k]
  rw [ite_eq_right l,wave_at a c.sound K u v e]
  have b := opposite c.sound c.labels c.trace (slice_zero c.sound) e z (Nat.pos_of_ne_zero l)
  obtain ⟨d,m⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  rw [m]
  exact edge_end y e (apart_end c.sound m (by omega))

end NR15.Tier.Deal.Mini
