import GMP.Near.Owners.Generate
import GMP.Near.Scale.Compute
import GMP.Near.Short.Direct
import GMP.Near.Catalog.Books
import GMP.Near.Catalog.Direct

/-!
# Static shape and immutable registration array

The argument to this setup routine bounds both the maximum size of a
short list and the maximum number of numerical cuts.
-/

namespace GMP.Near.Owners

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Header := ℕ × Cell.Shape × Short.Library
abbrev Data := Header × Window.Table
abbrev Seed := ℕ × Graph × Bins.Depot

def shape (m : ℕ) := Cell.plan (Time.width m)
def header (m : ℕ) (L : Short.Library) : Header := (L.1.size,shape m,L)
def chart (s : Header) (i : ℕ) : Cell.Chart := (s.2.1,s.2.2,i)

def measure (m : ℕ) := Cost.bind (Outer.bits m) fun w => keep w (Scale.doubling w)

theorem checkedMeasure : Checked Bit (fun m => keep m (measure m)) :=
  .pipe (Outer.checkedBits (.arg)) (.frame Scale.checkedDoubling)

theorem measure_spec (m : ℕ) :
    (measure m).1 = shape m ∧ (measure m).2 ≤ 12+12*Time.width m := by
  obtain ⟨eq,time⟩ := Outer.bits_spec m
  simp only [measure,Cost.bind,keep,Scale.doubling_eq,eq,shape,Cell.plan]
  exact ⟨trivial,by omega⟩

theorem fits (m : ℕ) : m ≤ (shape m).2 := by
  have le : m ≤ 2*m := by omega
  exact le.trans (Nat.le_pow_clog (by decide : 1 < 2) (2*m))

def preliminary := Fixed.both (fun v : Seed => measure v.1) (fun v => Short.setup v.2)

def complete (x : Cell.Shape × Short.Library) :=
  Cost.bind (Cost.size x.2.1) fun n => ret (n,x)

def layout (v : Seed) := Cost.bind (preliminary v) complete

theorem checkedLayout : Checked Bit (fun v => keep v (layout v)) := by
  have pre := Fixed.checkedBoth (Fixed.checkedLeft checkedMeasure)
    (Fixed.checkedRight Short.checkedSetup)
  have post : Checked Bit complete :=
    .bind (.size (.fst (.snd .arg))) (.value .swap)
  exact .pipe pre (.frame post)

theorem layout_spec : ∃ C, ∀ v : Seed,
    let z := layout v
    let L := (Short.setup v.2).1
    z.1 = header v.1 L ∧ Short.Listed v.2 L ∧
      z.2 ≤ C*(Short.size v.2+Short.amountOf v.2+1)+12*Time.width v.1 := by
  obtain ⟨A,a⟩ := Short.setup_spec
  refine ⟨A+17,?_⟩
  intro v
  obtain ⟨listed,cost⟩ := a v.2
  obtain ⟨dim,fee⟩ := measure_spec v.1
  simp only [layout,preliminary,Fixed.both,complete,Cost.bind,Cost.size,ret,dim,header]
  exact ⟨trivial,listed,by rw [Nat.add_mul]; omega⟩

end GMP.Near.Owners

/-!
# All nonempty charts are short

Only aggregate storage is charged, without a rectangular padding
factor times the number of owners.
-/

namespace GMP.Near.Owners

open GMP.Near.Bins (Feed Depot file owners Cuts Snapshot)
open GMP.Near.Index (Plan)

structure Good (y : Feed) (z : Depot) (m : ℕ) (s : Header) : Prop where
  exact : s.2.1 = shape m
  size : s.1 = s.2.2.1.size
  layout : ∃ b ≤ m, Short.Charted y z s.2.2 b

variable {y : Feed} {z : Depot} {s : Header} {i m : ℕ}

theorem Good.count (h : Good y z m s) : s.1 = owners (file z) :=
  h.size.trans h.layout.choose_spec.2.size

theorem Good.pos (h : Good y z m s) : 0 < s.1 := by
  rw [h.count,h.layout.choose_spec.2.labels.labels.count]
  exact Nat.succ_pos _

theorem Good.entry (h : Good y z m s) (hi : i < s.1) :
    Cell.Proper (chart s i) := by
  obtain ⟨_,fit,a⟩ := h.layout
  have ex : Cell.Exact s.2.1 := by rw [h.exact]; rfl
  have room := fit.trans ((fits m).trans_eq (congrArg Prod.snd h.exact.symm))
  exact Cell.Proper.build a ex room (hi.trans_eq h.count)

theorem Good.listed (h : Good y z m s) (hi : i < s.1) :
    Filter.Listed (chart s i) (file z) :=
  Filter.Listed.make h.layout.choose_spec.2 (hi.trans_eq h.count)

theorem Good.zero (h : Good y z m s) : Cell.length (chart s 0) = 0 := by
  change Short.extent s.2.2 0 = 0
  rw [Short.extent,h.layout.choose_spec.2.entry (h.pos.trans_eq h.count)]
  simp [Short.title]

theorem Good.sum (h : Good y z m s) :
    (∑ i ∈ Finset.range s.1, Cell.length (chart s i)) ≤ Bins.length z := by
  have a := h.layout.choose_spec.2
  have pre (i : ℕ) (le : i ≤ s.1) :
      ∑ j ∈ Finset.range i, Cell.length (chart s j) ≤ Bins.first z.1.2 i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have low := ih (Nat.le_of_succ_le le)
      have cap : Cell.length (chart s i) ≤ Bins.first z.1.2 (i+1)-Bins.first z.1.2 i :=
        a.span i (Nat.lt_of_succ_le (le.trans_eq h.size))
      have mono : Bins.first z.1.2 i ≤ Bins.first z.1.2 (i+1) :=
        a.stock.ready.le (le.trans_eq h.count)
      omega
  have eq : Bins.first z.1.2 s.1 = Bins.length z := by rw [h.count]; exact a.stock.ready.top
  exact (pre _ le_rfl).trans_eq eq

theorem Good.pay (h : Good y z m s) (A : ℕ) :
    (∑ i ∈ Finset.range s.1, A*(Cell.length (chart s i)+1))+
        s.1*7+A*(Cell.length (chart s 0)+1)+7 ≤
      (A+7)*(owners (file z)+Bins.length z+1) := by
  rw [← Finset.mul_sum,Finset.sum_add_distrib,h.zero]
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.mul_one,Nat.zero_add]
  have low := Nat.mul_le_mul_left A (Nat.add_le_add_right h.sum s.1)
  rw [Nat.add_comm (Bins.length z) s.1] at low
  rw [← h.count,Nat.add_mul,Nat.mul_succ A (s.1+Bins.length z),Nat.mul_add 7,Nat.mul_add 7,Nat.mul_comm 7 s.1]
  omega

end GMP.Near.Owners

namespace GMP.Near.Owners

open GMP.Near.Bins (Snapshot Cuts)
open GMP.Near.Filter (Descriptor)

structure Account where
  s : Header
  r : Book
  C : ℕ

namespace Account

variable {E : Type}

def key (a : Account) : Params := (a.s.2.1,a.C)
def left (a : Account) := a.r.left a.key
def right (a : Account) := a.r.right a.key
def factor (a : Account) := a.r.factor a.key

def asleep (a : Account) (c : Cuts) (S : Snapshot E) : Window.Predicate :=
  fun i => Dormant (chart a.s i) c S a.left

def awake (a : Account) (f : Descriptor) (c : Cuts) (S : Snapshot E) : Window.Predicate :=
  fun i => Present (chart a.s i) c S a.left a.right f

noncomputable def charge (a : Account) : Window.Charge :=
  fun i => balance (chart a.s i) a.left a.factor

noncomputable def ready (a : Account) : Window.Charge :=
  fun i => credit (chart a.s i) a.left a.right a.factor

noncomputable def money (a : Account) (v : Data) := Window.total a.s.1 a.charge v.2
noncomputable def bank (a : Account) (v : Data) := Window.total a.s.1 a.ready v.2

def Stored (a : Account) (c : Cuts) (S : Snapshot E) (v : Data) :=
  v.1 = a.s ∧ Window.Valid a.s.1 (a.asleep c S) v.2

def Running (a : Account) (f : Descriptor) (c : Cuts) (S : Snapshot E) (v : Data) :=
  v.1 = a.s ∧ Window.Valid a.s.1 (a.awake f c S) v.2

def fee (a : Account) := a.r.consult a.key + 12

noncomputable def ledger (a : Account) (f : Descriptor) : Catalog.Ledger E Data Data where
  stored := a.Stored
  valid _ := a.Running f
  money := a.money
  credit := a.bank
  fee := a.fee
  previous _ _ _ _ h g := ⟨h.1,h.2.mono (fun _ _ _ z => Dormant.later z g)⟩
  later _ _ _ _ _ h g := ⟨h.1,h.2.mono (fun _ _ _ z => Present.later z g)⟩

theorem discard (a : Account) (f : Descriptor) {c : Cuts} {S : Snapshot E} {v : Data}
    (h : a.Running f c S v) :
    a.Stored c S v ∧ a.money v ≤ a.bank v :=
  ⟨⟨h.1,h.2.mono (fun _ _ _ z => Present.discard z)⟩,
    Window.total_le _ _ (fun _ _ => drop _ _ _ _ _)⟩

theorem dimensions (a : Account) {p : Filter.Pack E} {g : Bins.Access E} {rev : Bool}
    (h : Paid p g rev a.r) :
    a.right.dim = dimension (Filter.repSize p.k) a.s.2.1 := by
  rw [← h.channels]; rfl

end Account
end GMP.Near.Owners

/-!
# Construction of all short-list dictionaries
-/

namespace GMP.Near.Owners

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed
open GMP.Near.Bins (Feed Depot file owners Snapshot)

def make (v : Header × ℕ) := Start.run (chart v.1 v.2)

theorem checkedMake : Checked Bit (fun v => keep v (make v)) := by
  have pre : Move Bit (fun v : Header × ℕ => (v.1.1,chart v.1 v.2)) := by
    unfold chart
    certify_cost
  have post : Move Bit (fun v : ℕ × Cell.Chart × Tile => (((v.1,v.2.1.1,v.2.1.2.1),v.2.1.2.2),v.2.2)) :=
    by certify_cost
  exact .output (.input pre (.frame Start.checked)) post

def create := Window.generate make Prod.fst
theorem checkedCreate : Checked Bit (fun x => keep x (create x)) :=
  Window.checkedGenerate (.fst .arg) checkedMake

def setup (x : Seed) := Cost.bind (layout x) fun s => keep s (create s)
theorem checkedSetup : Checked Bit (fun x => keep x (setup x)) :=
  .pipe checkedLayout (.frame checkedCreate)

variable {E : Type} {p : Filter.Pack E} {g : Bins.Access E} {rev : Bool}
  {a : Account} {y : Feed} {z : Depot} {m : ℕ}

theorem create_spec (h : Paid p g rev a.r) (ok : Good y z m a.s) :
    let w := create a.s
    (∀ S : Snapshot E, Window.Valid a.s.1 (a.asleep Catalog.empty S) w.1) ∧
      w.2 + Window.total a.s.1 a.charge w.1 ≤
        (a.r.opening a.key+7)*(owners (file z)+Bins.length z+1) := by
  let P : Window.Predicate := fun i t => ∀ S : Snapshot E, a.asleep Catalog.empty S i t
  let O := a.r.opening a.key
  have step (i) (hi : i < a.s.1) :
      let w := make (a.s,i)
      P i w.1 ∧ w.2+a.charge i w.1 ≤ O*(Cell.length (chart a.s i)+1) :=
    Start.spec (E := E) h.start (ok.entry hi) (l := a.left) rfl
      (h.lookup a.key).first a.factor
  obtain ⟨valid,cost⟩ := Window.generate_spec (p := make) (len := Prod.fst)
    (x := a.s) (B := a.charge) (P := P)
    (T := fun i => O*(Cell.length (chart a.s i)+1)) rfl ok.pos step
  exact ⟨fun S => valid.mono (fun _ _ _ a => a S),cost.trans (ok.pay _)⟩

def setupPrice (J : ℕ) (r : Book) (C m : ℕ) (z : Depot) :=
  (J+r.opening (shape m,C)+7)*(owners (file z)+Bins.length z+1)+12*Time.width m+1

def Built (E : Type) (y : Feed) (z : Depot) (m J : ℕ) (r : Book) (C : ℕ) (w : Run Data) :=
  let a := Account.mk w.1.1 r C
  Good y z m a.s ∧ (∀ S : Snapshot E, a.Stored Catalog.empty S w.1) ∧
    w.2+a.money w.1 ≤ setupPrice J r C m z

theorem setup_spec : ∃ J, ∀ {r : Book}, Paid p g rev r → ∀ C m y z,
    Bins.Stock z → Bins.Records y (Bins.file z) →
    (∃ b ≤ m, ∃ d, Layout y.1.1 y.1.2.size d b) →
    Built E y z m J r C (setup (m,y.1.1,z)) := by
  obtain ⟨J,prep⟩ := layout_spec
  refine ⟨J,?_⟩
  intro r h C m y z stock records b
  let s := (layout (m,y.1.1,z)).1
  let a := Account.mk s r C
  obtain ⟨eq,listed,time⟩ := prep (m,y.1.1,z)
  have good : Good y z m a.s := by
    change Good y z m (layout (m,y.1.1,z)).1
    rw [eq]
    obtain ⟨b,le,geom⟩ := b
    exact ⟨rfl,rfl,b,le,geom,stock,records,listed⟩
  obtain ⟨valid,cost⟩ := create_spec (a := a) h good
  refine ⟨good,fun S => ⟨rfl,valid S⟩,?_⟩
  change (layout (m,y.1.1,z)).2 + (create s).2+1+Window.total a.s.1 a.charge (create s).1 ≤ _
  change (layout (m,y.1.1,z)).2 ≤ J*(owners (file z)+Bins.length z+1)+12*Time.width m at time
  have key : a.key = (shape m,C) := Prod.ext good.exact rfl
  rw [key] at cost
  unfold setupPrice
  rw [Nat.add_assoc J, Nat.add_mul J]
  change (create s).2 + Window.total a.s.1 a.charge (create s).1 ≤
    (r.opening (shape m,C)+7)*(owners (file z)+Bins.length z+1) at cost
  omega

end GMP.Near.Owners

/-!
# Installing one arithmetic descriptor simultaneously at all owners
-/

namespace GMP.Near.Owners

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode
open GMP.Near.Bins (Snapshot Cuts Access owners file)
open GMP.Near.Catalog (Specification)
open GMP.Near.Filter (Descriptor Pack)

abbrev Phase (E : Type) := Specification E × Header

variable {E : Type}

def step (p : Pack E) : Window.Action (Phase E) :=
  fun z => Epoch.run p (((chart z.1.1.2 z.1.2,z.1.1.1.1.2),z.1.1.1.1.1),z.2)

theorem checkedStep (p : Pack E) : Checked Bit (fun v => keep v.1 (step p v)) := by
  have pre : Move Bit (fun z : (Phase E × ℕ) × Tile =>
      ((z.1.1.1.2,z.1.1.2.1),((chart z.1.1.2 z.1.2,z.1.1.1.1.2),z.1.1.1.1.1),z.2)) := by
    unfold chart
    certify_cost
  have post' : Move Bit (fun v : (ℕ × ℕ) × Reps.Prime.Env E × Tile =>
      (((((v.2.1.2,v.2.1.1.2),v.1.1),v.1.2,v.2.1.1.1.1,v.2.1.1.1.2.1),
        v.2.1.1.1.2.2),v.2.2)) := by
    certify_cost
  exact .output (.input pre (.frame (Epoch.checked p))) post'

def phaseSize (x : Phase E) := x.2.1
def install (p : Pack E) (v : Specification E × Data) :=
  keep v.2.1 (Window.sweep (step p) phaseSize ((v.1,v.2.1),v.2.2))

theorem checkedInstall (p : Pack E) : Checked Bit (fun v => keep v.1 (install p v)) :=
  .output (.input .unassoc (Window.checkedSweep (.fst (.snd .arg)) (checkedStep p))) .assoc

variable {a : Account} {p : Pack E} {g : Access E} {rev : Bool} {S : Snapshot E}
  {f : Descriptor} {U : Short.Menu} {m : ℕ} {i : ℕ} {y : Bins.Feed} {z : Bins.Depot}
  {c c' : Cuts} {e : E}

def per (a : Account) (k : ℕ) := a.r.activate a.key*(k+1)^4
def installationPrice (a : Account) (k : ℕ) := a.s.1*(per a k+12+2)+1

theorem switch (b : Paid p g rev a.r) (ok : Good y z m a.s) (valid : S.valid e)
    (enc : Filter.Encoded p S (file z) f a.C) (h : Short.Ordered U z c')
    (ref : Bins.Refines c c') (le : U.width ≤ m) :
    Window.Changes (step p) a.s.1 (((e,c'),U.copies),a.s)
      (a.asleep c S) (a.awake f c' S) a.charge a.ready (per a U.width) := by
  intro i hi t st
  have mode := (ok.listed hi).encoding enc valid
  have cap : c'.size ≤ (chart a.s i).1.2 := h.table.width.trans_le
    (le.trans ((fits m).trans_eq (congrArg Prod.snd ok.exact.symm)))
  have z := Epoch.spec b.epoch (ok.entry hi) st ref cap (a.dimensions b)
    (b.lookup a.key).second mode a.factor
  unfold Epoch.Done at z
  rw [h.table.width] at z
  exact z

theorem install_spec (b : Paid p g rev a.r) (ok : Good y z m a.s) (valid : S.valid e)
    (enc : Filter.Encoded p S (file z) f a.C) (h : Short.Ordered U z c')
    (ref : Bins.Refines c c') (le : U.width ≤ m) {v : Data} (old : a.Stored c S v) :
    let w := install p (((e,c'),U.copies),v)
    a.Running f c' S w.1 ∧ w.2+a.bank w.1 ≤ a.money v+installationPrice a U.width := by
  rcases v with ⟨s,t⟩
  have eq : s = a.s := old.1
  subst s
  obtain ⟨aa,paid⟩ := Window.sweep_valid (len := phaseSize)
    (x := (((e,c'),U.copies),a.s)) (n := a.s.1) rfl old.2
    (switch b ok valid enc h ref le)
  exact ⟨⟨rfl,aa⟩,paid⟩

end GMP.Near.Owners

namespace GMP.Near.Owners

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode
open GMP.Near.Bins (Snapshot Cuts Access owners file)
open GMP.Near.Filter (Descriptor Pack)
open GMP.Near.Aggregate (Message Choice)
open GMP.Near.Short (Columns)

variable {E : Type}

abbrev Letter (E : Type) := Message E Columns
abbrev Read (E : Type) := Letter E × Data

def prompt (v : Read E) : ℕ × Prompt E :=
  (v.1.2.1,chart v.2.1 v.1.2.1,v.1.1.1.1,v.1.1.1.2,v.1.1.2)

def lookup (p : Window.Act (Prompt E) ℕ) (v : Read E) :=
  let y := Window.work p (prompt v,v.2.2)
  (((v.2.1,y.1.1),y.1.2),y.2)

theorem checkedLookup (p : Window.Act (Prompt E) ℕ)
    (h : Checked Bit (fun z => keep z.1 (p z))) :
    Checked Bit (fun v => keep v.1.1 (lookup p v)) := by
  have pre : Move Bit (fun v : Read E => (v.2.1.1,prompt v,v.2.2)) := by
    unfold prompt chart
    certify_cost
  have post : Move Bit (fun v : ℕ × (ℕ × Prompt E) × Window.Table × ℕ =>
      (((v.2.1.2.2.1,v.2.1.2.2.2.1),v.2.1.2.2.2.2),
       ((v.1,v.2.1.2.1.1,v.2.1.2.1.2.1),v.2.2.1),v.2.2.2)) := by certify_cost
  exact .output (.input pre (.frame (Window.checked h))) post

def direct (p : Pack E) (rev : Bool) (g : Access E) : Aggregate.Small E Columns Data :=
  ⟨lookup (ask p rev g),checkedLookup _ (checkedAsk p rev g)⟩

def catalog (p : Pack E) (rev : Bool) (g : Access E) : Catalog.Local E ℕ Data Data Columns where
  setup := setup
  inspect := checkedSetup
  install := install p
  active := checkedInstall p
  discard := ret
  close := .value .arg
  small := direct p rev g

variable {a : Account} {p : Pack E} {g : Access E} {rev : Bool} {S : Snapshot E}
  {f : Descriptor} {U : Short.Menu} {m : ℕ} {i : ℕ} {y : Bins.Feed} {z : Bins.Depot}
  {c c' : Cuts} {e : E}

theorem start_law (b : Paid p g rev a.r) (ok : Good y z m a.s)
    (enc : Filter.Encoded p S (file z) f a.C) (le : U.width ≤ m) (c : Cuts) :
    Catalog.StartLaw (catalog p rev g) (a.ledger f) z S U c (installationPrice a U.width) :=
  fun _ _ _ valid old h ref => install_spec b ok valid enc h ref le old

theorem stop_law (p : Pack E) (rev : Bool) (g : Access E) (a : Account) (f : Descriptor) :
    Catalog.StopLaw (catalog p rev g) (a.ledger f) := by
  intro U c S v h
  obtain ⟨done,cost⟩ := a.discard f (c := c) (S := S) (v := v) h
  exact ⟨done,(Nat.zero_add _).trans_le cost⟩

end GMP.Near.Owners
