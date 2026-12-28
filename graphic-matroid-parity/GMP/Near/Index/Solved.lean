import GMP.Near.Index.Pair

/-!
# Asking a dictionary using one threshold per coordinate
-/

namespace GMP.Near.Index

open GMP.Cost GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Reps

structure Query (X : Type) where
  threshold : Reader X
  inspect : Geo.Observer X

def Similar (a : Form) (p : Palette) (f : ℕ → ℕ) (w z : Geo.Tag) :=
  ∀ i < a.plan.dim.k, keys a.feature p w i < f i ↔ keys a.feature p z i < f i

namespace Query

variable {X : Type} {q : Query X} {d : Cell.Chart} {a : Form} {p : Palette}
  {x : X} {s : Geo.Shelf} {b t c C : ℕ} {r : Rule}

structure Law (q : Query X) (d : Cell.Chart) (p : Palette) (a : Form) (x : X)
    (r : Rule) (c C : ℕ) : Prop where
  reads : Reads q.inspect a.plan C
  observes : r.tests d p a q.inspect x C
  cuts : ∃ f, q.threshold.Returns x a.plan.dim.k f c ∧
    ∀ w z, Correct d p a w → Correct d p a z → Similar a p f w z →
      (r.accepts w ↔ r.accepts z)

def run (q : Query X) (v : X × Geo.Shelf) :=
  Cost.bind (q.threshold.run v.1) fun cut => Geo.ask q.inspect ((v.1,cut),v.2)

theorem checked (q : Query X) : Checked Bit (fun z => keep z.1 (q.run z)) :=
  .pipe (checkedLeft q.threshold.checked)
    (.output (.input swapLast (Geo.checkedAsk q.inspect)) (.split .fst .arg))

def price (u : Plan) (c : ℕ) := Reader.price u.dim.k c+u.rate+1

theorem Law.spec (g : q.Law d p a x r c C) (h : Kept d p a s t b) :
    let z := q.run (x,s)
    Geo.data z.1.1 = Geo.data s ∧ r.answer p a s z.1.2 ∧
      ∃ b', Kept d p a z.1.1 t b' ∧ z.2+b' ≤ b+price a.plan c := by
  obtain ⟨f,read,eq⟩ := g.cuts
  obtain ⟨match',pay⟩ := read.table
  have same : r.consistent d p a (q.threshold.run x).1 := by
    intro w z u v similar
    apply eq _ _ u v
    intro i hi
    rw [← match' i hi]
    exact similar i hi
  obtain ⟨fixed,ans,b',ok,cost⟩ := h.ask g.reads g.observes same
  simp only [run,Cost.bind]
  exact ⟨fixed,ans,b',ok,by unfold price; omega⟩

end Query
end GMP.Near.Index

/-!
# The two geometric queries for a local color class
-/

namespace GMP.Near.Index

open GMP.Cost GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Reps
open GMP.Near.Bins (Cuts)

def edgeRule (d : Cell.Chart) (p : Palette) (x : ℕ) (α : ℕ → Bool) (P : ℕ → Prop) : Rule where
  accepts w := hue p w.2.2.1 ≠ x ∧ hue p w.2.2.2 ≠ x ∧ α w.2.2.1 ≠ α w.2.2.2
  result k := Eligible d p x P (k-1)

def repRule (d : Cell.Chart) (p : Palette) (x : ℕ) (P : ℕ → Prop) : Rule where
  accepts w := hue p w.2.2.1 ≠ x ∧ P w.2.2.1
  result k := Eligible d p x P (k-1)

abbrev Duo := Geo.Shelf × Geo.Shelf
abbrev Local := Store Duo

def listed (s : Duo) : Reports := fun b => if b then Lists s.2 else Lists s.1

def primary (u v : ℕ) := if u = 0 then v else u

variable {d : Cell.Chart} {p : Palette} {c : Cuts} {e a : Form} {s : Duo}
  {x i j : ℕ} {α : ℕ → Bool} {P : ℕ → Prop} {t : Sparse}

theorem negative_edge (visible : e.visible = Free d c)
    (h : (edgeRule d p x α P).answer p e s.1 0) : NoEdge d c (listed s) p x α := by
  rintro k clear i j ⟨l,r,f⟩ ni nj
  rw [← visible] at clear
  exact by_contra fun ne => h.2 rfl (k,l,i,j) r ⟨f,clear⟩ ⟨ni,nj,ne⟩

theorem negative_rep (visible : ∀ i, a.visible i)
    (h : (repRule d p x P).answer p a s.2 0) : NoRep (listed s) p x P := by
  rintro k i ⟨l,r,f⟩ ni y
  exact h.2 rfl (k,l,i,i) r ⟨f,visible k⟩ ⟨ni,y⟩

/-- The second index may use a superset `P` of the true condition `Q`.
For an empty result, the negative cross-edge and representative
tests still exclude every eligible `Q`-row. -/
def localResult (d : Cell.Chart) (p : Palette) (x : ℕ) (Q P : ℕ → Prop) (r : ℕ) :=
  if r = 0 then Union.Result (Eligible d p x Q) 0 else Eligible d p x P (r-1)

theorem resolve {Q : ℕ → Prop} (m : Inference d c α Q) (cover : ∀ i, Q i → P i)
    (cache : Cache d p t (Requested d c) (listed s))
    (edge : e.visible = Free d c) (rep : ∀ i, a.visible i)
    (h : (edgeRule d p x α P).answer p e s.1 i)
    (k : (repRule d p x P).answer p a s.2 j) :
    localResult d p x Q P (primary i j) := by
  by_cases hi : i = 0
  · subst i
    rw [primary,ite_eq_left rfl,localResult]
    by_cases hj : j = 0
    · subst j
      rw [ite_eq_left rfl]
      rw [Union.Result,ite_eq_left rfl]
      exact m.miss cache (negative_edge edge h)
        (fun _ i w n y => negative_rep rep k _ _ w n (cover i y))
    rw [ite_eq_right hj]
    exact k.1 hj
  rw [primary,ite_eq_right hi,localResult,ite_eq_right hi]
  exact h.1 hi

end GMP.Near.Index

namespace GMP.Near.Index

open GMP.Cost GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Reps
open GMP.Near.Bins (Cuts)

def accounts (d : Cell.Chart) (c : Cuts) (e a : Form) :=
  both (solo d e) (solo d a) (Requested d c)

theorem reports (d : Cell.Chart) (c : Cuts) {e a : Form}
    (he : e.rep = false) (ha : a.rep = true) (s : Duo) :
    (accounts d c e a).reports s = listed s := by
  funext b t
  cases b <;> simp [accounts,both,solo,soloReports,mergeReports,listed,he,ha]

namespace Search

abbrev Ticket (E : Type) := (E × ℕ) × Palette
abbrev State (E : Type) := Ticket E × Duo
abbrev Reply := Geo.Shelf × ℕ
abbrev Mid (E : Type) := Ticket E × Reply × Geo.Shelf
abbrev Final (E : Type) := Ticket E × Reply × Reply
abbrev Input (E : Type) := (E × ℕ) × Local

variable {E : Type} (f g : Query (Ticket E))

def runFirst (x : State E) :=
  let z := f.run (x.1,x.2.1)
  ((z.1,x.2.2),z.2)

theorem checkedFirst : Checked Bit (fun x => keep x.1 (runFirst f x)) := by
  have pre : Move Bit (fun v : State E => (v.2.2,v.1,v.2.1)) := by certify_cost
  have post : Move Bit (fun v : Geo.Shelf × Ticket E × Reply =>
      (v.2.1,v.2.2,v.1)) := by certify_cost
  exact .output (.input pre (.frame f.checked)) post

def runSecond (x : Mid E) := keep x.2.1 (g.run (x.1,x.2.2))

theorem checkedSecond : Checked Bit (fun x => keep x.1 (runSecond g x)) := by
  have pre : Move Bit (fun v : Mid E => (v.2.1,v.1,v.2.2)) := by certify_cost
  have post : Move Bit (fun v : Reply × Ticket E × Reply =>
      (v.2.1,v.1,v.2.2)) := by certify_cost
  exact .output (.input pre (.frame g.checked)) post

def take (x : Final E) := primary x.2.1.2 x.2.2.2
def formula : Formula Bit (take (E := E)) := by fixed_formula

def finish (x : Final E) :=
  Cost.bind (formula.run x) fun i => ret ((x.2.1.1,x.2.2.1),i)

theorem checkedFinish : Checked Bit (fun x : Final E => keep x.1 (finish x)) := by
  have post : Move Bit (fun v : Final E × ℕ =>
      (v.1.1,(v.1.2.1.1,v.1.2.2.1),v.2)) := by certify_cost
  exact .bind formula.check (.value post)

def both (x : State E) :=
  Cost.bind (runFirst f x) fun y =>
  Cost.bind (runSecond g (x.1,y)) fun z => finish (x.1,z)

theorem checkedBoth : Checked Bit (fun x => keep x.1 (both f g x)) :=
  .pipe (checkedFirst f) (.pipe (checkedSecond g) checkedFinish)

def run (x : Input E) :=
  let y := both f g ((x.1,x.2.1),x.2.2.2)
  (((x.2.1,x.2.2.1,y.1.1),y.1.2),y.2)

theorem checked : Checked Bit (fun x => keep x.1 (run f g x)) := by
  have pre : Move Bit (fun x : Input E => (x.2.2.1,(x.1,x.2.1),x.2.2.2)) := by certify_cost
  have post : Move Bit (fun v : Sparse × Ticket E × Duo × ℕ =>
      (v.2.1.1,(v.2.1.2,v.1,v.2.2.1),v.2.2.2)) := by certify_cost
  exact .output (.input pre (.frame (checkedBoth f g))) post

end Search
end GMP.Near.Index

namespace GMP.Near.Index.Search

open GMP.Cost GMP.Near.Reps GMP.Reduction.ArrayCode
open GMP.Near.Bins (Cuts)

variable {E : Type} {f g : Query (Ticket E)} {d : Cell.Chart} {p : Palette} {a l : Form}
  {e : E} {s : Duo} {r : Sparse} {b t x H J C D U V : ℕ} {α : ℕ → Bool}
  {P Q : ℕ → Prop} {c : Cuts}

structure Law (f g : Query (Ticket E)) (d : Cell.Chart) (c : Cuts) (l a : Form)
    (e : E) (α : ℕ → Bool) (Q P : ℕ → Prop) (C D U V : ℕ) : Prop where
  numerical : Inference d c α Q
  cover : ∀ i, Q i → P i
  edge : l.rep = false
  representative : a.rep = true
  free : l.visible = Free d c
  all : ∀ i, a.visible i
  first : ∀ p x, Reps.Ready (Cell.length d) p →
    f.Law d p l ((e,x),p) (edgeRule d p x α P) C U
  second : ∀ p x, Reps.Ready (Cell.length d) p →
    g.Law d p a ((e,x),p) (repRule d p x P) D V

def Bound (E : Type) (H : ℕ) := ∀ x : Final E, (formula.run x).2 ≤ H
theorem bounded (E : Type) : ∃ H, Bound E H := formula.bounded

def price (l a : Form) (C D H : ℕ) := Query.price l.plan C+Query.price a.plan D+H+3

def request (e : E) (x : ℕ) (p : Palette) : Ticket E := ((e,x),p)

theorem run_eq (f g : Query (Ticket E)) (e : E) (x : ℕ) (p : Palette) (r : Sparse) (s : Duo) :
    run f g ((e,x),p,r,s) =
      let u := request e x p
      let i := f.run (u,s.1)
      let j := g.run (u,s.2)
      let h := formula.run (u,i.1,j.1)
      (((p,r,i.1.1,j.1.1),primary i.1.2 j.1.2),i.2+(j.2+(h.2+1)+1)+1) := by
  simp only [run,both,runFirst,runSecond,finish,Cost.bind,keep,formula.value,
    ret,take,request,Nat.add_zero]

theorem keep_reports {s y : Duo} (u : Geo.data y.1 = Geo.data s.1)
    (v : Geo.data y.2 = Geo.data s.2) : listed y = listed s := by
  funext k w
  cases k <;> simp [listed,Lists,u,v]

theorem Law.spec (h : Law f g d c l a e α Q P C D U V) (m : Bound E H)
    (v : Stored d (accounts d c l a) (p,r,s) t b) (x : ℕ) :
    let z := run f g ((e,x),p,r,s)
    ∃ b', Stored d (accounts d c l a) z.1.1 t b' ∧ z.2+b' ≤ b+price l a C D H ∧
      z.1.1.1 = p ∧ localResult d p x Q P z.1.2 := by
  obtain ⟨ready,cache,i,j,he,hr,rfl⟩ := v
  change Cache d p r (Requested d c) ((accounts d c l a).reports s) at cache
  rw [reports d c h.edge h.representative] at cache
  obtain ⟨ue,re,i',le,pe⟩ := (h.first p x ready).spec he
  obtain ⟨ur,rr,j',lr,pr⟩ := (h.second p x ready).spec hr
  have ans := resolve h.numerical h.cover cache h.free h.all re rr
  let u := request e x p
  let y := f.run (u,s.1)
  let z := g.run (u,s.2)
  have keep : listed (y.1.1,z.1.1) = listed s := keep_reports ue ur
  have cost := m (u,y.1,z.1)
  simp only [run_eq]
  refine ⟨i'+j',⟨ready,?_,i',j',le,lr,rfl⟩,?_,trivial,ans⟩
  · rw [reports d c h.edge h.representative,keep]
    exact cache
  change y.2+(z.2+((formula.run (u,y.1,z.1)).2+1)+1)+1+(i'+j') ≤ i+j+_
  change y.2+i' ≤ i+_ at pe
  change z.2+j' ≤ j+_ at pr
  unfold price
  omega

end GMP.Near.Index.Search
