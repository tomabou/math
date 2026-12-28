import GMP.Near.Owners.Install

/-!
# Uniform prices for every owner of a short list

The scalar coordinate algorithms are allowed to cost C operations.
The following quantities are only used for proofs. No directory or
program computes any of the accounting constants.
-/

namespace GMP.Near.Owners

open GMP.Near.Micro
open GMP.Near.Index (Plan)

abbrev Params := Cell.Shape × ℕ

def effort (x : Params) := x.1.1+x.2

structure Book where
  k : ℕ
  first : Geo.Dim → ℕ
  second : Geo.Dim → ℕ
  start : Start.Schedule
  epoch : Epoch.Constants
  queries : Filter.Rates

namespace Book

def provision (k : ℕ) (p : Geo.Dim → ℕ) (M : ℕ) (x : Params) : Plan :=
  let d := dimension k x.1
  ⟨d,p d*(Filter.Inspect.fee x.2 M+1)⟩

def left (r : Book) := provision Filter.edgeSize r.first r.queries.firstCost
def right (r : Book) := provision (Filter.repSize r.k) r.second r.queries.secondCost

def factor (r : Book) (x : Params) := r.queries.factor (r.left x) (r.right x) x.2 x.1

def opening (r : Book) (x : Params) := Start.charge r.start (r.left x) (r.factor x) x.1
def activate (r : Book) (x : Params) := Epoch.charge r.epoch (r.right x) x.2 x.1
def consult (r : Book) (x : Params) := r.queries.fee (r.left x) (r.right x) x.2 x.1

def price (r : Book) (x : Params) := r.opening x + r.activate x + r.consult x

end Book

variable {E : Type}

structure Paid (p : Filter.Pack E) (a : Bins.Access E) (rev : Bool) (r : Book) : Prop where
  channels : r.k = p.k
  first : Poly Geo.Dim.work r.first
  second : Poly Geo.Dim.work r.second
  start : Start.Tariff r.start
  epoch : Epoch.Costs E p.k r.epoch
  queries : Filter.Tariff E p a rev r.queries
  lookup : ∀ x : Params, Filter.Budget p rev r.queries (r.left x) (r.right x) x.2

theorem book (p : Filter.Pack E) (a : Bins.Access E) (rev : Bool) :
    ∃ r, Paid p a rev r := by
  obtain ⟨l,pl,left⟩ := Index.service (Filter.Inspect.observer p rev false)
  obtain ⟨u,pu,right⟩ := Index.service (Filter.Inspect.observer p rev true)
  obtain ⟨s,hs⟩ := Start.tariff
  obtain ⟨y,hy⟩ := Epoch.costs E p.k
  obtain ⟨q,hq⟩ := Filter.tariff p a rev
  let r := Book.mk p.k l u s y q
  refine ⟨r,rfl,pl,pu,hs,hy,hq,?_⟩
  intro x
  have l' := left (r.left x) (Filter.Inspect.fee x.2 q.firstCost) le_rfl
  have u' := right (r.right x) (Filter.Inspect.fee x.2 q.secondCost) le_rfl
  exact ⟨l'.1,u'.1,rfl,rfl,l'.2,u'.2⟩

end GMP.Near.Owners

/-!
# Polynomial accounting for owner-level programs
-/

namespace GMP.Near.Owners

open GMP.Near.Micro GMP.Near.Reps
open GMP.Near.Index (Plan)

theorem level : Poly effort (fun x => x.1.1) :=
  (Poly.param _).mono (fun _ => Nat.le_add_right _ _)

theorem user : Poly effort Prod.snd :=
  (Poly.param _).mono (fun _ => Nat.le_add_left _ _)

theorem high : Poly effort (fun x => height x.1) := (level.plus 3).times 10

theorem lists (k : ℕ) : Poly effort (fun x => (dimension k x.1).lists) :=
  (high.plus 2).power k

theorem work (k : ℕ) : Poly effort (fun x => (dimension k x.1).work) :=
  ((Poly.const _ k).add high).add (lists k)

structure Supplied (u : Params → Plan) : Prop where
  k : Poly effort (fun x => (u x).dim.k)
  levy : Poly effort (fun x => (u x).levy)
  rate : Poly effort (fun x => (u x).rate)

variable {l u : Params → Plan} {B T : Params → ℕ}

theorem supplied (k : ℕ) {p : Geo.Dim → ℕ} (a : Poly Geo.Dim.work p) (M : ℕ) :
    Supplied (Book.provision k p M) := by
  have dim := polyCompose (f := fun x : Params => dimension k x.1) a (work k)
  have base := dim.mul (((user.plus (4*M)).plus 5).plus 1)
  exact ⟨Poly.const _ k,base.mul ((((lists k).plus 1).mul (high.plus 1)).plus 1),base⟩

theorem Supplied.grow (h : Supplied u) (C : ℕ) (a : Poly effort B) :
    Poly effort (fun x => Index.Grow.price (u x) C (B x)) :=
  (((Poly.const _ (2*C)).add h.levy).add
    ((Poly.const _ 3).add (h.k.mul (a.plus 7)))).plus 3

theorem Supplied.query (h : Supplied u) (a : Poly effort B) :
    Poly effort (fun x => Index.Query.price (u x) (B x)) :=
  (((Poly.const _ 3).add (h.k.mul (a.plus 7))).add h.rate).plus 1

theorem records (a : Poly effort B) (C : ℕ) :
    Poly effort (fun x => charges (B x) C) :=
  ((Poly.const _ 6).mul (((a.plus C).plus 1).plus 2)).plus 1

theorem stage (a : Poly effort B) (C D : ℕ) :
    Poly effort (fun x => Stage.fee (B x) C D x.1.1) :=
  ((((Poly.const _ C).mul ((level.plus 1).power D)).plus C).add (records a C)).plus 2

theorem changes : Poly effort (fun x => Cell.changes x.1) := by
  have k := level.plus 1
  exact (((k.mul k).mul k).mul k).mul k

theorem brush (a : Poly effort B) (C D K M : ℕ) :
    Poly effort (fun x => Brush.price (B x) C D K M x.1) := by
  have s := ((Poly.const _ K).add ((changes.mul ((stage a C D).plus 2)).plus 1)).plus 1
  exact ((Poly.const _ M).add (((Poly.const _ C).add s).plus 1)).plus 1

theorem prime (a : Poly effort B) (C D : ℕ) :
    Poly effort (fun x => Prime.price (B x) C D x.1.1) :=
  ((Poly.const _ C).add ((((Poly.const _ C).mul ((level.plus 1).power D)).add
      (records a C)).plus 1)).plus 5

end GMP.Near.Owners

namespace GMP.Near.Owners

open GMP.Near.Micro GMP.Near.Reps
open GMP.Near.Index (Plan)

variable {l u : Params → Plan} {B : Params → ℕ}

theorem permanent (h : Supplied l) (r : Start.Constants) :
    Poly effort (fun x => Start.price r (l x) x.1) := by
  have g := (h.grow r.push (Poly.const _ r.edge)).plus 1
  have b := brush g r.node r.exponent r.length r.update
  exact (((Poly.const _ r.reserve).mul ((level.plus 1).power r.degree)).add
    ((b.plus (2*r.sweep)).plus 8)).plus 1

theorem start (h : Supplied l) (a : Poly effort B) (r : Start.Schedule) :
    Poly effort (fun x => Start.charge r (l x) (B x) x.1) :=
  ((((Poly.const _ r.colors).add (permanent h r.permanent)).add
    ((Poly.const _ r.extra).mul ((level.plus 1).power r.degree))).plus 4).add
      (a.mul (level.plus 2))

theorem epoch (h : Supplied u) (r : Epoch.Constants) (a : Poly id r.mark) :
    Poly effort (fun x => Epoch.charge r (u x) x.2 x.1) := by
  have m := a.change (fun x : Params => x.1.1) (v := effort) (fun _ => Nat.le_add_right _ _)
  have z := (h.grow r.push ((user.plus r.channel).plus 3)).plus 1
  have y := ((((Poly.const _ 2).mul level).plus 1).power 4).plus 1
  exact (((m.mul (level.plus 1)).add
    ((Poly.const _ r.reserve).mul ((level.plus 1).power r.power))).plus 3).add
      ((prime z r.setup r.degree).mul y)

theorem allowance (h : Supplied l) (a : Supplied u) (r : Filter.Rates) :
    Poly effort (fun x => r.allowance (l x) (u x) x.2 x.1) := by
  have p := (h.grow r.push (Poly.const _ r.edge)).plus 1
  have q := (a.grow r.push ((user.plus r.feature).plus 3)).plus 1
  have paint := brush ((p.add q).plus 1) r.node r.exponent r.length r.update
  have f := h.query (Poly.const _ r.firstCut)
  have s := a.query ((user.plus (2*r.secondCut)).plus 2)
  exact paint.add (((f.add s).plus r.combine).plus 3)

theorem rate (a : Poly effort B) (C : ℕ) :
    Poly effort (fun x => Color.Engine.scale (B x) C) :=
  ((a.plus (4*C)).plus 44).add ((a.plus C).plus 11)

theorem fee (a : Poly effort B) (C : ℕ) :
    Poly effort (fun x => Color.Engine.price (B x) C) :=
  (((Poly.const _ 2).mul ((a.plus C).plus 11)).plus C).plus 1

theorem Paid.poly {E : Type} {p : Filter.Pack E} {a : Bins.Access E}
    {rev : Bool} {r : Book} (b : Paid p a rev r) : Poly effort r.price := by
  have left := supplied Filter.edgeSize b.first r.queries.firstCost
  have right := supplied (Filter.repSize r.k) b.second r.queries.secondCost
  have budget := allowance left right r.queries
  have t := rate budget r.queries.top
  exact ((Owners.start left t r.start).add (Owners.epoch right r.epoch b.epoch.poly)).add
    (fee budget r.queries.top)

end GMP.Near.Owners
