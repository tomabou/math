import GMP.Near.Engine.Answer

/-!
# Uniform rates

The setup, activation and query prices are affine in the same
one-list bound. Multiplication by any positive height allowance
therefore only increases all three estimates.
-/

namespace GMP.Near.Engine

namespace Rates

def setup (h : Rates) (A : ℕ) :=
  let C := h.basic.static
  let F := h.basic.bins.start
  C*(1+(2*C+2))+F*(1+2*(2*C+2))+1 + A*(1+(2*C+2))+1

def install (h : Rates) (c T : ℕ) :=
  Scale.weight h.basic.bins h.gather c T*(2*h.basic.static+2)

def query (h : Rates) (F : ℕ) :=
  Scale.access h.basic.static h.basic.bins.cache h.basic.route F

def price (h : Rates) (c I T F : ℕ) := I + h.install c T + h.query F

variable {k A B C D J L U Z : ℕ} {x : Batch k} {h : Rates}

theorem epoch {x : Batch k} (paid : x.b*U ≤ L*Scale.rowsCost x.s x.b)
    (rate : L ≤ J) : U ≤ x.epoch J := by
  rw [Batch.epoch,Nat.le_div_iff_mul_le x.pos,Nat.mul_comm U]
  exact paid.trans (Nat.mul_le_mul rate (Nat.le_add_left _ _))

theorem fee (rate : h.query A ≤ J) :
    Catalog.queryPrice h.basic.static h.basic.bins.cache h.basic.route (Near.width x.n) A ≤
      x.fee J :=
  (Scale.query _ _ _ _ x.n).trans (Nat.mul_le_mul_right _ rate)

private theorem left (pos : 0 < L) (u : U ≤ A*L) (C : ℕ) : C+U ≤ (C+A)*L := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ pos) u

private theorem right (pos : 0 < L) (u : U ≤ A*L) (C : ℕ) : U+C ≤ (A+C)*L := by
  rw [Nat.add_mul]
  exact Nat.add_le_add u (Nat.le_mul_of_pos_right _ pos)

private theorem times (u : U ≤ A*L) (C : ℕ) : U*C ≤ A*C*L :=
  (Nat.mul_le_mul_right C u).trans_eq (Nat.mul_right_comm ..)

theorem setup_le (h : Rates) (pos : 0 < L) (b : Z ≤ A*L) :
    h.setup Z ≤ h.setup A*L := right pos (left pos (times b _) _) _

theorem install_le (h : Rates) (c : ℕ) (pos : 0 < L) (b : Z ≤ A*L) :
    h.install c (Z*(c+1)^4+1) ≤ h.install c (A*(c+1)^4+1)*L :=
  times (right pos (right pos (left pos (right pos (times b _) _) _) _) _) _

theorem query_le (h : Rates) (pos : 0 < L) (b : Z ≤ A*L) :
    h.query Z ≤ h.query A*L := by
  have m := right pos (right pos (left pos b (17+h.basic.bins.cache+h.basic.route)) 2) 8
  have le := Nat.mul_le_mul_left h.basic.static m
  rw [← Nat.mul_assoc] at le
  exact right pos (right pos (left pos le _) _) _

theorem portions (h : Rates) (c I T F L : ℕ) : I*L ≤ h.price c I T F*L ∧
    h.install c T*L ≤ h.price c I T F*L ∧ h.query F*L ≤ h.price c I T F*L := by
  rw [price,Nat.add_mul,Nat.add_mul]
  omega

end Rates

end GMP.Near.Engine

/-!
# The packed machine

There are exactly 8c digits per rank. All other descriptors are
passed as scalar parameters or are part of the physical tables.
-/

namespace GMP.Near.Engine

open GMP.Near.Bins (Network Depot Records file)
open GMP.Near.Aggregate (feed Formed)
open GMP.Near.Tiny (Tape Register Params)

variable {E : Type} {k c d J : ℕ} {a : Ports E} {f rev : Bool} {h : Rates}
    {x : Batch k} {t : Tiny.Rates} {N : Network} {z : Depot}

def small (a : Ports E) (f rev : Bool) (c : ℕ) : Machine E Params Tape Register :=
  ⟨f,rev,a,Tiny.catalog (8*c) rev a.read a.gate⟩

def Batch.shape (x : Batch k) (f : Bool) : Tiny.Shape := (Catalog.extent f x.s,x.cuts)
def Batch.packedPlan (x : Batch k) (f : Bool) : Params := (Scale.chip x.n,x.shape f)

def smallFrame (c : ℕ) (x : Batch k) (f : Bool) (t : Tiny.Rates)
    (N : Network) (z : Depot) (w : Tiny.Kit) : Frame E Tape Register where
  N := N
  z := z
  book _ := Tiny.ledger (8*c) (feed N.g x.r) z (x.shape f) w t.credit t.fee

def TinyCharge (t : Tiny.Rates) (c : ℕ) := t.masks*((c+1)^6+1)

theorem smallService {w : Tiny.Kit}
    (bounds : Tiny.Bounds (8*c) rev a.read a.gate t)
    (fits : Fits x c d)
    (data : Formed (Pure.graph f k) h.basic.static x.s x.r N)
    (records : Records (feed N.g x.r) (file z))
    (kit : Tiny.Stored (8*c) (feed N.g x.r) z (x.shape f) w)
    (state : h.install c (TinyCharge t c) ≤ J)
    (query : h.query t.fee ≤ J) :
    Service (small a f rev c) h x c J (smallFrame c x f t N z w) := by
  have source := Pure.sourceFile fits.ready data records
  refine ⟨fun _ => rfl,fun _ => rfl,?_,fun _ => Tiny.stop_law (8*c) rev a.read a.gate (feed N.g x.r) z (x.shape f) w t.credit t.fee,?_,fun _ => Rates.fee query⟩
  · intro S V U v B P phase prev
    have test := source.tests phase.tests
    refine ⟨_,bounds.begin kit test phase.slots prev,?_⟩
    intro d' ok
    apply Rates.epoch _ state
    exact fits.scale.state data records fits.parts ok (phase.slots.trans fits.room)
      phase.copies phase.pick phase.gate h.basic.bins t (x.shape f) fits.room
  intro S U v e q j cols P question d' _ valid
  exact Tiny.service (y := feed N.g x.r) bounds.queries
    (source.names question.names) valid question.matchTest question.exact

end GMP.Near.Engine

namespace GMP.Near.Engine

variable {E : Type} {k c d J : ℕ} {a : Ports E} {f rev : Bool} {h : Rates}
    {x : Batch k} {t : Tiny.Rates}

theorem smallBound (bounds : Tiny.Bounds (8*c) rev a.read a.gate t)
    (h : Rates) (f : Bool) (k : ℕ) :
    ∃ A, ∀ x : Batch k, ∀ d J, Fits x c d → x.tiny = true → A ≤ J →
      Supplied (small a f rev c) h x c J (x.packedPlan f) := by
  obtain ⟨I,init⟩ := Scale.tiny_initial f k c h.basic.static h.basic.bins.start t
  refine ⟨h.price c I (TinyCharge t c) t.fee,?_⟩
  intro x d J fits tiny bound N z data stock records
  have part : x.b^10000 ≤ Time.width x.n := of_decide_eq_true tiny
  have span := fits.ranks.trans (Scale.chips x.n c)
  have le := Pure.threshold (f := f) data fits.ready fits.axes
  obtain ⟨w,kit,loaded⟩ := bounds.loaded (s := Scale.chip x.n) (d := x.shape f)
    stock records le span
  have time := init x.s (Pure.graph f k) x.r N z x.cuts x.b fits.scale fits.positive part
    data records fits.parts fits.room
  have hi := h.portions c I (TinyCharge t c) t.fee 1
  simp only [Nat.mul_one] at hi
  have cert := smallService bounds fits data records kit
    (hi.2.1.trans bound) (hi.2.2.trans bound)
  refine ⟨_,_,⟨⟨(smallFrame (E := E) c x f t N z w).book,rfl,cert⟩,?_⟩,loaded⟩
  exact time.trans (Nat.mul_le_mul_right x.amount (hi.1.trans bound))

end GMP.Near.Engine

/-!
# The geometric machine

The descriptor of the temporary dictionary is rebuilt at every
epoch. The permanent dictionary and its potential survive.
-/

namespace GMP.Near.Engine

open GMP.Near.Bins (Network Depot Records file)
open GMP.Near.Aggregate (feed Formed)
open GMP.Near.Owners (Data Account Header)

variable {E : Type} {k c d J : ℕ} {a : Ports E} {f rev : Bool} {h : Rates}
    {x : Batch k} {r : Owners.Rates} {N : Network} {z : Depot}

def large (a : Ports E) (f rev : Bool) : Machine E ℕ Data Data :=
  ⟨f,rev,a,Owners.catalog a.filter rev a.read⟩

def Batch.longPlan (x : Batch k) (f : Bool) := Catalog.extent f x.s+x.cuts

noncomputable def largeFrame (N : Network) (z : Depot) (w : Account) : Frame E Data Data where
  N := N
  z := z
  book v := w.ledger (Pure.descriptor v)

theorem largeService {t : Header}
    (bounds : Owners.Bounds a.filter a.read rev r)
    (fits : Fits x c d) (big : x.tiny = false)
    (data : Formed (Pure.graph f k) h.basic.static x.s x.r N)
    (records : Records (feed N.g x.r) (file z))
    (good : Owners.Good (feed N.g x.r) z (x.longPlan f) t)
    (state : h.install c (Scale.burden r (x.longPlan f) x.extra*(c+1)^4+1) ≤ J)
    (query : h.query (Account.mk t r.book x.extra).fee ≤ J) :
    Service (large a f rev) h x c J (largeFrame N z ⟨t,r.book,x.extra⟩) := by
  have source := Pure.sourceFile fits.ready data records
  let w : Account := ⟨t,r.book,x.extra⟩
  refine ⟨fun _ => rfl,fun _ => rfl,?_,
    fun v => Owners.stop_law a.filter rev a.read w (Pure.descriptor v),?_,fun _ => Rates.fee query⟩
  · intro S V U v B P phase prev
    have enc := source.encoded (phase.coordinates big)
    have wide : U.width ≤ x.longPlan f := phase.slots.trans (Nat.le_add_left _ _)
    refine ⟨_,Owners.start_law (a := w) bounds.paid good enc wide prev,?_⟩
    intro d' ok
    apply Rates.epoch _ state
    exact fits.scale.geometric data records fits.parts ok (phase.slots.trans fits.room)
      phase.copies phase.pick phase.gate h.basic.bins good r x.extra h.gather
  intro S U v e q j cols P question d' ok valid
  have test := question.test big
  exact Owners.respond (a := w) bounds.paid good (source.names question.names) valid ok
    (source.encoded (question.coordinates big)) (source.clipped test)
    question.matchTest question.exact test.pair

end GMP.Near.Engine

namespace GMP.Near.Engine

open GMP.Near.Owners (Account)

variable {E : Type} {a : Ports E} {rev : Bool} {r : Owners.Rates}

theorem largeBound (bounds : Owners.Bounds a.filter a.read rev r)
    (h : Rates) (f : Bool) (k c d : ℕ) :
    ∃ A D, ∀ x : Batch k, ∀ J, Fits x c d → x.tiny = false → A*x.height^D ≤ J →
      Supplied (large a f rev) h x c J (x.longPlan f) := by
  obtain ⟨B,D,burden⟩ := Scale.burden_bound bounds (Partition.smallFactor f k) c d
  refine ⟨h.price c (h.setup B) (B*(c+1)^4+1) B,D,?_⟩
  intro x J fits big bound N z data stock records
  have pos : 0 < x.height^D := pow_pos (Scale.levels_pos _ _) _
  have extent : Catalog.extent f x.s ≤ Partition.smallFactor f k*Scale.period x.n x.b :=
    (congrArg (Partition.smallFactor f k * ·) fits.scale.stride).le
  have cap : Scale.burden r (x.longPlan f) x.extra ≤ B*x.height^D :=
    burden x.n x.level _ _ _ extent fits.room fits.query
  have layout := Pure.threshold (f := f) data fits.ready fits.axes
  have enough : Catalog.extent f x.s ≤ x.longPlan f := Nat.le_add_right _ _
  obtain ⟨t,good,loaded⟩ := bounds.loaded stock records ⟨_,enough,layout⟩
    x.extra (Pure.descriptor blank)
  have cost := fits.scale.opening data records fits.parts
    (Scale.initial_cost r (x.longPlan f) x.extra z fits.positive) h.basic.bins.start
  obtain ⟨setup,install,fee⟩ := h.portions c (h.setup B) (B*(c+1)^4+1) B (x.height^D)
  have init := (h.setup_le pos cap).trans (setup.trans bound)
  have state := (h.install_le c pos cap).trans (install.trans bound)
  have query := (h.query_le pos ((Scale.raw_query good r x.extra).trans cap)).trans (fee.trans bound)
  have cert := largeService bounds fits big data records good state query
  let w : Account := ⟨t,r.book,x.extra⟩
  refine ⟨_,_,⟨⟨(largeFrame (E := E) N z w).book,rfl,cert⟩,?_⟩,loaded⟩
  exact cost.trans (Nat.mul_le_mul_right x.amount init)

end GMP.Near.Engine

/-!
# One bound valid at both sides of the threshold

The constants are uniform over all batch lengths and all legal
contents of all application arrays.
-/

namespace GMP.Near.Engine

variable {E : Type}

structure Bounds (a : Ports E) (f rev : Bool) (k c d : ℕ) (h : Rates) (A D : ℕ) : Prop where
  positive : 0 < A
  packed : Uniform (small a f rev c) k h
  ordinary : Uniform (large a f rev) k h
  tiny : ∀ x : Batch k, Fits x c d → x.tiny = true →
    Supplied (small a f rev c) h x c (x.allowance A D) (x.packedPlan f)
  geometric : ∀ x : Batch k, Fits x c d → x.tiny = false →
    Supplied (large a f rev) h x c (x.allowance A D) (x.longPlan f)

theorem bounds (a : Ports E) (f rev : Bool) (k c d : ℕ) :
    ∃ h A D, Bounds a f rev k c d h A D := by
  obtain ⟨h,u⟩ := uniform (small a f rev c) k
  obtain ⟨_,t⟩ := Tiny.uniform_bounds (8*c) rev a.read a.gate
  obtain ⟨_,r⟩ := Owners.uniform_bounds a.filter a.read rev
  obtain ⟨A,pack⟩ := smallBound (a := a) t h f k
  obtain ⟨B,D,wide⟩ := largeBound (a := a) r h f k c d
  refine ⟨h,A+B+1,D,Nat.succ_pos _,u,⟨u.common,u.gather⟩,?_,?_⟩
  · intro x fits tiny
    apply pack _ _ _ fits tiny
    rw [Batch.allowance,tiny,ite_eq_left rfl]
    omega
  intro x fits big
  apply wide _ _ fits big
  rw [Batch.allowance,big,ite_eq_right Bool.false_ne_true]
  exact Nat.mul_le_mul_right _ (by omega)

end GMP.Near.Engine
