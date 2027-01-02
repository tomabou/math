import NR15.Tier.VbDrift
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


def front (x : Hand F) (y : Evidence F) (p : Print.File F) (a b : Roll.Addr) (m : ℕ) :=
  if 0 < m ∧ Print.showing p a m ∧ Print.showing p b m then
    contact x y a.2.1 b.2.1 - delta x y p a.2.1 b.2.1 m
  else 0

def exterior (x : Hand F) (y : Evidence F) (p : Print.File F) (a b : Roll.Addr) :=
  if a.2.1 < Level.count p.2.1 then
    if b.2.1 < Level.count p.2.1 then 0
    else front x y p a b (Print.meet p a.2.1 b.2.1)
  else if b.2.1 < Level.count p.2.1 then -front x y p b a (Print.meet p b.2.1 a.2.1)
  else 0

def entry (x : Hand F) (y : Evidence F) (p : Print.File F) (a b : Roll.Addr) : F :=
  if a.1 = p.1 then
    if b.1 = p.1 then
      if a.2.2 then (if b.2.2 then 0 else -1) else (if b.2.2 then 1 else 0)
    else 0
  else if b.1 = p.1 then 0 else
    if a.2.2 then if b.2.2 then 0 else Print.inward p a b
    else if b.2.2 then -Print.inward p b a else exterior x y p a b

theorem meeting (p : Print.File F) : Print.meet (slab p) = Print.meet p := by
  funext i k
  simp only [Print.meet,Fold.thin_width,Fold.thin_boundary]

theorem inward (p : Print.File F) (u v : Roll.Addr) :
    Print.inward (slab p) u v = Print.inward p u v := by
  rw [Print.inward,meeting]
  simp only [slab,thin_fund]
  rfl

variable {u v : Roll.Addr}
  (site₀ : Site x X ρ j f) (c : Print.Effective X T D g ρ M)
  (W : Grid F) (y : Fold.Full n X (Wave.survey X W))
include site₀ c y
theorem front_at (b : u.2.1 = i.val) (d : v.2.1 = k.val)
    (l : currentPin n X i = j) (h : currentPin n X k = j)
    (e : Wave.ink X i) (z : ¬Wave.ink X k) :
    front (light x) (evidence x X W) (slab (Print.file X)) u v
      (Print.meet (slab (Print.file X)) u.2.1 v.2.1) =
    Print.forward (Print.file X) u v := by
  have t : 0 < boundary X i.val k.val :=
    ((slice_zero c.sound).common_iff c.sound i k).mpr (l.trans h.symm)
  simp only [front,Print.forward,b,d,meeting,c.angle,
    show Print.showing (slab (Print.file X)) = Print.showing (Print.file X) from rfl,
     show contact (light x) = contact x from rfl, contact_at site₀ c W y l h e z,correction site₀ c W y h z t]
  rfl

theorem exterior_at (b : u.2.1 = i.val) (d : v.2.1 = k.val)
    (l : currentPin n X i = j) (h : currentPin n X k = j) :
    exterior (light x) (evidence x X W) (slab (Print.file X)) u v =
      Print.across (Print.file X) u v := by
  rw [exterior,Print.across]
  have t : u.2.1 < Level.count (Print.file X).2.1 ↔ Wave.ink X i := by rw [b];rfl
  have m : v.2.1 < Level.count (Print.file X).2.1 ↔ Wave.ink X k := by rw [d];rfl
  rw [show Level.count (slab (Print.file X)).2.1 = Level.count (Print.file X).2.1 from rfl]
  by_cases e : Wave.ink X i <;> by_cases z : Wave.ink X k
  · rw [ite_eq_left (t.mpr e),ite_eq_left (m.mpr z),ite_eq_left (t.mpr e),ite_eq_left (m.mpr z)]
  · rw [ite_eq_left (t.mpr e),ite_eq_right (mt m.mp z),ite_eq_left (t.mpr e),
      ite_eq_right (mt m.mp z),front_at site₀ c W y b d l h e z]
  · rw [ite_eq_right (mt t.mp e),ite_eq_left (m.mpr z),ite_eq_right (mt t.mp e),
      ite_eq_left (m.mpr z),front_at site₀ c W y d b h l z e]
  rw [ite_eq_right (mt t.mp e),ite_eq_right (mt m.mp z),ite_eq_right (mt t.mp e),
    ite_eq_right (mt m.mp z)]

end NR15.Tier.Deal.Mini
