import GMP.Near.Index.Observer
import GMP.Near.Fixed.Map

/-!
# Constructing a fixed-length list of coordinates or thresholds

Each callback produces one word. The list is allocated and filled
explicitly even when the callback uses only a few comparisons.
-/

namespace GMP.Near.Index

open GMP.Cost GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

structure Reader (X : Type) where
  count : ℕ
  read : X × ℕ → Run ℕ
  check : Checked Bit (fun v => keep v (read v))

namespace Reader

variable {X : Type} {c k : ℕ} {x : X} {f : ℕ → ℕ}

def run (r : Reader X) := Fixed.map r.count r.read

theorem checked (r : Reader X) : Checked Bit (fun v => keep v (r.run v)) :=
  checkedMap r.count r.check

def Returns (r : Reader X) (x : X) (k : ℕ) (f : ℕ → ℕ) (c : ℕ) :=
  r.count = k ∧ ∀ i < k, (r.read (x,i)).1 = f i ∧ (r.read (x,i)).2 ≤ c

def price (k c : ℕ) := 3+k*(c+7)

theorem Returns.table {r : Reader X} (h : r.Returns x k f c) :
    (∀ j < k, Geo.get (r.run x).1 j = f j) ∧ (r.run x).2 ≤ price k c := by
  obtain ⟨rfl,a⟩ := h
  have spec := map_spec (x := x) (p := r.read) (fun i v => v = f i) a
  exact spec.2

def readFixed (k : ℕ) {v : X × ℕ → ℕ} (u : Formula Bit v) : Reader X where
  count := k
  read := (Micro.Code.fixed (fun _ => 0) u).run
  check := (Micro.Code.fixed (fun _ => 0) u).checked

theorem fixed (k : ℕ) {v : X × ℕ → ℕ} (u : Formula Bit v) :
    ∃ c, ∀ x, (readFixed k u).Returns x k (fun i => v (x,i)) c := by
  obtain ⟨n,d,h⟩ := (Micro.Code.fixed (fun _ => 0) u).time
  refine ⟨n,fun x => ⟨rfl,fun i _ => ⟨(Micro.Code.fixed (fun _ => 0) u).value (x,i),?_⟩⟩⟩
  simpa [readFixed] using h (x,i)

end Reader

abbrev Writer (E : Type) := Reader (Reps.Work E)

def Encodes {E : Type} (r : Writer E) (d : Cell.Chart) (a : Form) (e : E) (c : ℕ) :=
  ∀ p, Reps.Ready (Cell.length d) p → ∀ m : Reps.Message, m.1 = a.rep →
    ∀ i j, m.2.2.1 = i+1 → m.2.2.2 = j+1 →
      Reps.Sound d p a.rep m.2.1 i j →
        r.Returns (e,p,m) a.plan.dim.k (keys a.feature p (Reps.stamp p m)) c

end GMP.Near.Index

namespace GMP.Near.Index.Grow

open GMP.Cost GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode
open GMP.Near.Reps

abbrev Input (E : Type) := Work E × Geo.Shelf
abbrev Mid (E : Type) := Input E × Array ℕ

variable {E : Type} (r : Writer E)

def tag (z : Mid E) := stamp z.1.1.2.1 z.1.1.2.2
def formula : Formula Bit (tag (E := E)) := by fixed_formula

def submit (z : Mid E) :=
  Cost.bind (formula.run z) fun t => Geo.record ((t,z.2),z.1.2)

theorem checkedSubmit : Checked Bit (fun z => keep z.1.1 (submit (E := E) z)) := by
  have pre : Move Bit (fun z : Mid E × Geo.Tag => (z.1.1.1,(z.2,z.1.2),z.1.1.2)) := by
    certify_cost
  exact letKeep (e := fun z : Mid E => z.1.1) formula.check
    (.output (.input pre (.frame Geo.checkedRecord)) (.split .arg .snd))

def fill (x : Input E) := Cost.bind (r.run x.1) fun v => submit (x,v)

theorem checkedFill : Checked Bit (fun z => keep z.1 (fill r z)) :=
  .pipe (checkedLeft r.checked) checkedSubmit

def nonempty (x : Input E) :=
  decide (0 < x.1.2.2.2.2.1) && decide (0 < x.1.2.2.2.2.2)

def test : Formula Bit (nonempty (E := E)) := by fixed_formula

def run (x : Input E) :=
  branch (test.run x) (fun _ => fill r x) (fun _ => ret x.2)

theorem checked : Checked Bit (fun z => keep z.1 (run r z)) :=
  branchKeep (e := Prod.fst) (y := fill r) (z := fun x => ret x.2)
    test.check (checkedFill r) (.value .arg)

structure Bounds (E : Type) (B : ℕ) : Prop where
  stamp : ∀ v : Mid E, (formula.run v).2 ≤ B
  flag : ∀ v : Input E, (test.run v).2 ≤ B

theorem bounded (E : Type) : ∃ B, Bounds E B := by
  obtain ⟨J,h⟩ := (formula (E := E)).bounded
  obtain ⟨K,g⟩ := (test (E := E)).bounded
  exact ⟨J+K,fun _ => (h _).trans (Nat.le_add_right ..),
    fun _ => (g _).trans (Nat.le_add_left ..)⟩

def price (u : Plan) (B c : ℕ) := 2*B + u.levy + Reader.price u.dim.k c + 3

end GMP.Near.Index.Grow

namespace GMP.Near.Index.Grow

open GMP.Cost GMP.Near.Reps

variable {E : Type} {r : Writer E} {d : Cell.Chart} {p : Palette} {a : Form}
  {s : Geo.Shelf} {m : Message} {i j B c t b : ℕ} {e : E}

theorem tag_ok (kind : m.1 = a.rep) (x : m.2.2.1 = i+1) (y : m.2.2.2 = j+1)
    (safe : Safe d p m) {u : Array ℕ}
    (w : ∀ k < a.plan.dim.k, Geo.get u k = keys a.feature p (stamp p m) k) :
    Fit d p a (stamp p m) (Geo.get u) := by
  refine ⟨le_rfl,fun _ => ⟨?_,w⟩⟩
  simp only [stamp,x,y,Nat.add_sub_cancel,← kind]
  exact safe _ _ x y

theorem fill_spec (bound : Bounds E B) (law : Encodes r d a e c)
    (w : Writes a.plan) (kind : m.1 = a.rep) (x : m.2.2.1 = i+1) (y : m.2.2.2 = j+1)
    (h : Kept d p a s (t+1) b) (ok : Reps.Ready (Cell.length d) p) (safe : Safe d p m) :
    let z := fill r ((e,p,m),s)
    ∃ b', Kept d p a z.1 t b' ∧ z.2+b' ≤ b+(B+a.plan.levy+Reader.price a.plan.dim.k c+2) ∧
      (∀ u, Lists s u → Lists z.1 u) ∧ Lists z.1 (stamp p m) := by
  have g : Sound d p a.rep m.2.1 i j := kind ▸ safe _ _ x y
  obtain ⟨coords,pay⟩ := (law p ok m kind i j x y g).table
  let u := r.run (e,p,m)
  let z := (stamp p m,u.1)
  obtain ⟨b',v,fee,old,current⟩ := h.insert (h := z) w (tag_ok kind x y safe coords)
  simp only [fill,Cost.bind,submit,formula.value,tag]
  have extra := bound.stamp (((e,p,m),s),u.1)
  refine ⟨b',v,?_,old,current⟩
  change u.2+((formula.run (((e,p,m),s),u.1)).2+(Geo.record (z,s)).2+1)+1+b' ≤ _
  change u.2 ≤ _ at pay
  omega

theorem spec (bound : Bounds E B) (law : Encodes r d a e c)
    (w : Writes a.plan) (kind : m.1 = a.rep)
    (h : Kept d p a s (t+1) b) (ok : Reps.Ready (Cell.length d) p) (safe : Safe d p m) :
    let z := run r ((e,p,m),s)
    ∃ b', Kept d p a z.1 t b' ∧ z.2+b' ≤ b+price a.plan B c ∧
      (∀ u, Lists s u → Lists z.1 u) ∧
      ∀ i j, m.2.2.1 = i+1 → m.2.2.2 = j+1 → Lists z.1 (stamp p m) := by
  have flag := bound.flag ((e,p,m),s)
  simp only [run,branch,test.value,nonempty,Bool.and_eq_true,decide_eq_true_eq,ret]
  unfold price
  split
  next yes =>
    obtain ⟨i,x⟩ := Nat.exists_eq_succ_of_ne_zero yes.1.ne'
    obtain ⟨j,y⟩ := Nat.exists_eq_succ_of_ne_zero yes.2.ne'
    obtain ⟨b',v,pay,old,now⟩ := fill_spec bound law w kind x y h ok safe
    exact ⟨b',v,by omega,old,fun _ _ _ _ => now⟩
  next no =>
    refine ⟨b,h.trim (Nat.le_succ _),by omega,fun _ y => y,?_⟩
    intro i j x y
    exact (no ⟨by omega,by omega⟩).elim

end GMP.Near.Index.Grow

/-!
# Single-shelf phases

At startup only edges are retained. When opening an epoch
only representatives are retained. The discarded side of the
message interface has no storage and incurs just its flag test.
-/

namespace GMP.Near.Index

open GMP.Cost GMP.Near.Reps GMP.Queries.Digit GMP.Reduction.ArrayCode

def soloReports (b : Bool) (s : Geo.Shelf) : Reports :=
  fun k w => k = b → Lists s w

def solo (d : Cell.Chart) (a : Form) : Ledger Geo.Shelf where
  reserve p := Kept d p a
  reports := soloReports a.rep
  requested := fun _ => a.rep = true

variable {E : Type}

def isRep (x : Grow.Input E) := x.1.2.2.1

def choose (r : Writer E) (b : Bool) (x : Grow.Input E) :=
  if b then branch (ret (isRep x)) (fun _ => Grow.run r x) (fun _ => ret x.2)
  else branch (ret (isRep x)) (fun _ => ret x.2) (fun _ => Grow.run r x)

def one (r : Writer E) (b : Bool) : Sink E Geo.Shelf where
  push := choose r b
  checked := by
    have test : Expr Bit (fun x : Grow.Input E => ret (isRep x)) :=
      .value .bit (.fst (.snd (.snd (.fst .arg))))
    cases b
    · exact branchKeep (e := Prod.fst) (y := fun x => ret x.2)
        (z := Grow.run r) test (.value .arg) (Grow.checked r)
    exact branchKeep (e := Prod.fst) (y := Grow.run r)
      (z := fun x => ret x.2) test (Grow.checked r) (.value .arg)

theorem choose_eq (r : Writer E) (b : Bool) (x : Grow.Input E) :
    choose r b x =
      if isRep x = b then ((Grow.run r x).1,(Grow.run r x).2+1) else (x.2,1) := by
  cases b <;> cases h : isRep x <;> simp [choose,branch,h,ret]

variable {r : Writer E} {d : Cell.Chart} {a : Form} {B c : ℕ} {e : E}

theorem one_law (bound : Grow.Bounds E B) (law : Encodes r d a e c) (w : Writes a.plan) :
    Reps.Law d (one r a.rep) e (solo d a) (Grow.price a.plan B c+1) where
  trim _ _ _ _ _ h le := Kept.trim h le
  paint _ _ _ _ h ok _ hi c _ := Kept.paint h ok hi c
  push := by
    intro p s t b h ok m safe
    change Kept d p a s (t+1) b at h
    simp only [one,solo,choose_eq]
    by_cases eq : isRep ((e,p,m),s) = a.rep
    · rw [ite_eq_left eq]
      change m.1 = a.rep at eq
      obtain ⟨b',v,pay,old,current⟩ := Grow.spec bound law w eq h ok safe
      refine ⟨b',v,by omega,fun _ _ k t => old _ (k t),?_⟩
      intro i j x y _
      have listed := current i j x y
      exact ⟨p.1,fun _ => by simpa [stamp,x,y] using listed,ok.marked _ (safe _ _ x y).1.1,ok.marked _ (safe _ _ x y).2.1.1⟩
    · rw [ite_eq_right eq]
      refine ⟨b,h.trim (Nat.le_succ _),by omega,Extends.refl _,?_⟩
      exact safe.issue ok (fun k => (eq k).elim)

end GMP.Near.Index

/-!
# Combining the permanent and temporary indices

A message passes through two one-bit guards. Only one of the
indices can carry out an insertion. Their stored credits are
added and their capacities are kept separately.
-/

namespace GMP.Near.Index

open GMP.Cost GMP.Near.Reps GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {E S T : Type}

def send (x : Sink E S) (y : Sink E T) (v : Work E × S × T) :=
  Cost.bind (x.push (v.1,v.2.1)) fun s => keep s (y.push (v.1,v.2.2))

def pair (x : Sink E S) (y : Sink E T) : Sink E (S × T) where
  push := send x y
  checked := by
    have pre : Move Bit (fun v : Work E × S × T => (v.2.2,v.1,v.2.1)) := by certify_cost
    have mid : Move Bit (fun v : T × Work E × S => (v.2.2,v.2.1,v.1)) := by certify_cost
    have post : Move Bit (fun v : S × Work E × T => (v.2.1,v.1,v.2.2)) := by certify_cost
    exact .pipe (.output (.input pre (.frame x.checked)) mid) (.output (.frame y.checked) post)

def both (l : Ledger S) (r : Ledger T) (Q : Request) : Ledger (S × T) where
  reserve p u t b := ∃ i j, l.reserve p u.1 t i ∧ r.reserve p u.2 t j ∧ b = i+j
  reports u := mergeReports (l.reports u.1) (r.reports u.2)
  requested := Q

variable {x : Sink E S} {y : Sink E T} {l : Ledger S} {r : Ledger T} {Q : Request}
  {d : Cell.Chart} {e : E} {A B : ℕ}

theorem both_extend {W X Y Z : Reports} (f : Extends W X) (g : Extends Y Z) :
    Extends (mergeReports W Y) (mergeReports X Z) := by
  intro b
  cases b
  · exact f false
  exact g true

theorem both_issued {W X : Reports} {p : Palette} {m : Message}
    (a : ∀ i, Q i → r.requested i) (u : Issued l.requested W p m)
    (v : Issued r.requested X p m) :
    Issued Q (mergeReports W X) p m := by
  intro i j hi hj request
  cases eq : m.1
  · have w := u i j hi hj (fun t => (Bool.false_ne_true (eq.symm.trans t)).elim)
    rw [eq] at w
    exact w
  have w := v i j hi hj (fun t => a _ (request t))
  rw [eq] at w
  exact w

theorem pair_law (f : Reps.Law d x e l A) (g : Reps.Law d y e r B)
    (a : ∀ i, Q i → r.requested i) :
    Reps.Law d (pair x y) e (both l r Q) (A+B+1) where
  trim := by
    rintro p s t b n ⟨i,j,u,v,rfl⟩ le
    exact ⟨_,_,f.trim _ _ _ _ _ u le,g.trim _ _ _ _ _ v le,rfl⟩
  paint := by
    rintro p s t b ⟨i,j,u,v,rfl⟩ ok k hk c hc
    exact ⟨_,_,f.paint _ _ _ _ u ok k hk c hc,g.paint _ _ _ _ v ok k hk c hc,rfl⟩
  push := by
    rintro p s t b ⟨i,j,u,v,rfl⟩ ok m safe
    obtain ⟨i',hu,pu,eu,iu⟩ := f.push _ _ _ _ u ok m safe
    obtain ⟨j',hv,pv,ev,iv⟩ := g.push _ _ _ _ v ok m safe
    simp only [pair,send,Cost.bind,keep,both]
    exact ⟨i'+j',⟨i',j',hu,hv,rfl⟩,by omega,both_extend eu ev,both_issued a iu iv⟩

end GMP.Near.Index
