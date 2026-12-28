import GMP.Near.Reps.Update

/-!
# A checked local-color brush
-/

namespace GMP.Near.Reps

open GMP.Near.Cell GMP.Cost GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

structure Layout (E : Type) where
  chart : E → Chart
  view : View Bit chart

abbrev Store (S : Type) := Palette × Stage.Data S

namespace Brush

abbrev Input (E S : Type) := Color.Request E × Store S
abbrev Scalars := Shape × Radix.Key × ℕ
abbrev Mid (E S : Type) := ((Color.Request E × Scalars) × Stage.Data S) × (ℕ × Picks) × Sparse

variable {E S : Type} (a : Layout E) (g : Sink E S)

def take (v : Chart × ℕ × ℕ) : Scalars := (v.1.1,point v.1 v.2.1,v.2.2+1)
def takeFormula : Formula Bit take := by fixed_formula

def fetch (v : Input E S) := take (a.chart v.1.1,v.1.2.1,v.2.1.1)

def fetchFormula : Formula Bit (fetch (S := S) a) :=
  Formula.focus (h := fun v : Input E S => (a.chart v.1.1,v.1.2.1,v.2.1.1))
    (.pair (.comp (.fst (.fst .arg)) a.view)
      (.pair (.fst (.snd (.fst .arg))) (.fst (.fst (.snd .arg))))) takeFormula

def applyTo (x : Input E S × Scalars) :=
  let e := x.1.1.1
  let i := x.1.1.2.1
  let c := x.1.1.2.2
  let k := x.2.2.2
  Cost.bind (edit.run ((i,c,k),x.1.2.1.2)) fun s =>
    keep (k,s) (Stage.sweep g ((e,(k,s),x.2.1,x.2.2.1,i),x.1.2.2))

theorem checkedApplyTo : Checked Bit (fun x => keep x.1.1 (applyTo g x)) := by
  have pre : Move Bit (fun x : Input E S × Scalars =>
      (((x.1.1,x.2),x.1.2.2),(x.1.1.2.1,x.1.1.2.2,x.2.2.2),x.1.2.1.2)) := by certify_cost
  have mid : Move Bit (fun x : Mid E S =>
      (x.1.1.1.2.2,(x.1.1.1.1,(x.1.1.2.2.2,x.2.2),x.1.1.2.1,x.1.1.2.2.1,x.1.1.1.2.1),x.1.2)) := by
    certify_cost
  have post : Move Bit (fun x : ℕ × Stage.Job E × Stage.Data S =>
      ((x.2.1.1,x.2.1.2.2.2.2,x.1),x.2.1.2.1,x.2.2)) := by certify_cost
  exact .pipe (.output (.input pre (.frame edit.checked)) mid)
    (.output (.frame (Stage.checkedSweep g)) post)

def run (v : Input E S) :=
  Cost.bind ((fetchFormula a).run v) fun t => applyTo g (v,t)

theorem checked : Checked Bit (fun v => keep v.1 (run a g v)) :=
  letKeep (e := Prod.fst) (fetchFormula a).check (checkedApplyTo g)

def current (z : Store S × ℕ) := hue z.1.1 z.2

def make : Color.Brush E (Store S) where
  run := run a g
  check := checked a g
  read := current
  current := Formula.focus (h := fun v : Store S × ℕ => (v.1.1,v.2))
    (by certify_cost) pigmentFormula

end Brush
end GMP.Near.Reps

namespace GMP.Near.Reps

open GMP.Near.Cell GMP.Cost GMP.Reduction.ArrayCode

def Stored {S : Type} (d : Chart) (L : Ledger S) (u : Store S) (t b : ℕ) :=
  Ready (Cell.length d) u.1 ∧
  Cache d u.1 u.2.1 L.requested (L.reports u.2.2) ∧
  L.reserve u.1 u.2.2 (t*Stage.slotsPerUpdate d.1) b

namespace Brush

variable {E S : Type} {d : Chart} {a : Layout E} {g : Sink E S} {L : Ledger S} {e : E}
  {A C D K M t b i c : ℕ} {u : Store S}

structure Bounds (a : Layout E) (S : Type) (C D K M : ℕ) : Prop where
  stage : Stage.Bounds E S C D
  count : Stage.Counted E K
  fetch : ∀ x : Input E S, ((fetchFormula a).run x).2 ≤ M

theorem bounded (a : Layout E) (S : Type) : ∃ C D K M, Bounds a S C D K M := by
  obtain ⟨C,D,b⟩ := Stage.bounded E S
  obtain ⟨K,c⟩ := Stage.counted E
  obtain ⟨M,z⟩ := (fetchFormula (S := S) a).bounded
  exact ⟨C,D,K,M,b,c,z⟩

def price (A C D K M : ℕ) (v : Shape) := M+(C+Stage.price A C D K v+1)+1

theorem evaluate (eq : a.chart e = d) (g : Sink E S) (u : Store S) (i c : ℕ) :
    run a g ((e,i,c),u) =
      let p := change u.1 i c
      let z := Stage.sweep g (Stage.job e d p i,u.2)
      let x := (fetchFormula a).run ((e,i,c),u)
      let w := edit.run ((i,c,u.1.1+1),u.1.2)
      ((p,z.1),x.2+(w.2+z.2+1)+1) := by
  simp only [run,Cost.bind,(fetchFormula a).value,applyTo,edit.value,keep,fetch,eq,take,
    Stage.job,change]

theorem pay {x y z u v : ℕ} (h : x ≤ M) (j : y ≤ C)
    (k : z+u ≤ b+Stage.price A C D K (v,t)) :
    x+(y+z+1)+1+u ≤ b+price A C D K M (v,t) := by
  unfold price
  omega

theorem update (m : Bounds a S C D K M) (eq : a.chart e = d) (a' : Proper d)
    (law : Law d g e L A) (h : Stored d L u (t+1) b)
    (hi : i < Cell.length d) (hc : c ≤ Cell.length d) :
    let z := run a g ((e,i,c),u)
    ∃ b', Stored d L z.1 t b' ∧ z.2+b' ≤ b+price A C D K M d.1 ∧
      Color.Wrote (Cell.length d) (hue u.1) (hue z.1.1) i c := by
  obtain ⟨v,cached,ready⟩ := h
  rw [Nat.succ_mul] at ready
  have r := law.paint _ _ _ _ ready v _ hi _ hc
  have nxt := v.next hi hc
  obtain ⟨b',newCache,res,cost⟩ := Stage.sweep_spec (z := u.2)
    m.stage a' law m.count hi nxt (cached.begin i c) r
  simp only [evaluate eq]
  refine ⟨b',⟨nxt,newCache,res⟩,?_,v.wrote hi c⟩
  exact pay (m.fetch ((e,i,c),u)) (m.stage.edit _) cost

theorem law (m : Bounds a S C D K M) (eq : a.chart e = d) (a' : Proper d)
    (s : Law d g e L A) :
    Color.Law (Cell.length d) (make a g) e (Stored d L) (price A C D K M d.1) where
  trim _ _ _ _ h le :=
    ⟨h.1,h.2.1,s.trim _ _ _ _ _ h.2.2 (Nat.mul_le_mul_right _ le)⟩
  act _ _ _ h _ hi _ hc := update m eq a' s h hi hc

end Brush
end GMP.Near.Reps

/-!
# First activation of all singleton colors
-/

namespace GMP.Near.Reps.Seed

open GMP.Near.Cell GMP.Cost GMP.Near.Fixed GMP.Near.Micro GMP.Queries.Digit
open GMP.Reduction.ArrayCode

variable {E S : Type} (a : Layout E) (g : Sink E S)

def blank (d : Chart) := (empty (Cell.length d),Geo.blank (2*Cell.count d.1))

def zero := fun _ : Chart => 0

def code : Code zero blank := by
  let p := Geo.spareCode zero (f := fun d => 2*Cell.length d) (by fixed_formula)
  let q := Geo.spareCode zero (f := fun d => 2*Cell.count d.1) (by fixed_formula)
  exact ((Code.fixed zero (f := zero) (by fixed_formula)).both p).both q

def init (v : (Chart × E) × S) :=
  let z := code.run v.1.1
  ((z.1.1,z.1.2,v.2),z.2)

theorem checkedInit :
    Checked Bit (fun v : (Chart × E) × S => keep v.1 (init v)) := by
  have pre : Move Bit (fun v : (Chart × E) × S => ((v.1.2,v.2),v.1.1)) := by certify_cost
  have post : Move Bit (fun v : (E × S) × Chart × Palette × Sparse =>
      ((v.2.1,v.1.1),v.2.2.1,v.2.2.2,v.1.2)) := by certify_cost
  exact .output (.input pre (.frame code.checked)) post

def next (i : ℕ) (e : E) (s : Store S) :=
  Cost.bind (Cost.add i 1) fun j => Brush.run a g ((e,i,j),s)

theorem checkedNext : Checked Bit (fun x : ℕ × (E × ℕ) × Store S =>
    keep x.2.1 (next a g x.1 x.2.1.1 x.2.2)) := by
  have pre : Move Bit (fun x : (ℕ × (E × ℕ) × Store S) × ℕ =>
      (x.1.2.1.2,(x.1.2.1.1,x.1.1,x.2),x.1.2.2)) := by certify_cost
  have post : Move Bit (fun x : ℕ × Color.Request E × Store S =>
      ((x.2.1.1,x.1),x.2.2)) := by certify_cost
  exact letKeep (e := fun x : ℕ × (E × ℕ) × Store S => x.2.1)
    (.idx .add (.fst .arg) (.lit .index 1))
    (.output (.input pre (.frame (Brush.checked a g))) post)

def amount : Formula Bit (fun e => Cell.length (a.chart e)) :=
  Formula.focus a.view (by fixed_formula)

def fill (x : E × Store S) :=
  Cost.bind ((amount a).run x.1) fun n => loop n (fun i => next a g i x.1) x.2

theorem checkedFill : Checked Bit (fun x => keep x.1 (fill a g x)) :=
  letKeep (e := Prod.fst) (Formula.focus (.fst .arg) (amount a)).check
    (checkedDynamic (body := fun e i => next a g i e) (checkedNext a g))

end GMP.Near.Reps.Seed

namespace GMP.Near.Reps.Seed

open GMP.Queries.Digit GMP.Near.Cell GMP.Cost GMP.Reduction.ArrayCode

variable {E S : Type} {d : Chart} {a : Layout E} {g : Sink E S} {L : Ledger S} {e : E}
  {A J t b i : ℕ} {u : Store S}

def Fresh (z : Store S) (k : ℕ) := ∀ i < k, hue z.1 i = i+1

def Inv (L : Ledger S) (d : Chart) (t i : ℕ) (z : Store S) (b : ℕ) :=
  Stored d L z (t+(Cell.length d-i)) b ∧ Fresh z i

theorem advance (m : Color.Law (Cell.length d) (Brush.make a g) e (Stored d L) A)
    (hi : i < Cell.length d) (old : Inv L d t i u b) :
    let z := next a g i e u
    ∃ b', Inv L d t (i+1) z.1 b' ∧ z.2+b' ≤ b+(A+2) := by
  obtain ⟨h,r⟩ := old
  rw [show t+(Cell.length d-i) = t+(Cell.length d-(i+1))+1 by omega] at h
  obtain ⟨b',ok,pay,wrote⟩ := m.act _ _ _ h i hi (i+1) hi
  simp only [Brush.make] at ok pay wrote
  simp only [next,Cost.add,Cost.bind]
  refine ⟨b',⟨ok,?_⟩,by omega⟩
  intro j hj
  change Color.Wrote (Cell.length d) (hue u.1) (hue (Brush.run a g ((e,i,i+1),u)).1.1) i (i+1) at wrote
  rw [wrote j (hj.trans_le hi)]
  split
  next eq => rw [eq]
  next ne => exact r j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) ne)

def Bound (a : Layout E) (J : ℕ) :=
  (∀ x, ((amount a).run x).2 ≤ J) ∧ ∀ d, (code.run d).2 ≤ J

theorem bound (a : Layout E) : ∃ J, Bound a J := by
  obtain ⟨K,h⟩ := (amount a).bounded
  obtain ⟨M,d,t⟩ := code.time
  refine ⟨K+M,fun _ => (h _).trans (Nat.le_add_right ..),?_⟩
  intro x
  have cost : (code.run x).2 ≤ M := by simpa [zero] using t x
  omega

theorem fill_spec (m : Color.Law (Cell.length d) (Brush.make a g) e (Stored d L) A)
    (h : Bound a J) (eq : a.chart e = d) (v : Stored d L u (t+Cell.length d) b) :
    let z := fill a g (e,u)
    ∃ b', Stored d L z.1 t b' ∧ Fresh z.1 (Cell.length d) ∧
      z.2+b' ≤ b+(J+(Cell.length d*(A+2+2)+1)+1) := by
  have init : Inv L d t 0 u b := ⟨v,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨b',⟨ok,fresh⟩,cost⟩ := Color.paid_loop
    (n := Cell.length d) (c := A+2) (f := fun i => next a g i e)
    (Inv L d t) init (fun _ hi _ _ r => advance m hi r)
  rw [Nat.sub_self,Nat.add_zero] at ok
  simp only [fill,Cost.bind,(amount a).value,eq]
  have bound := h.1 e
  exact ⟨b',ok,fresh,by omega⟩

def layout (E : Type) : Layout (Chart × E) := ⟨Prod.fst,.fst .arg⟩

def run (g : Sink (Chart × E) S) (v : (Chart × E) × S) :=
  Cost.bind (init v) fun u => fill (layout E) g (v.1,u)

theorem checked (g : Sink (Chart × E) S) : Checked Bit (fun x => keep x.1 (run g x)) :=
  .pipe checkedInit (checkedFill (layout E) g)

def price (A J : ℕ) := A+2*J+8

theorem spec {g : Sink (Chart × E) S} {s : S}
    (m : Color.Law (Cell.length d) (Brush.make (layout E) g) (d,e) (Stored d L) A)
    (h : Bound (layout E) J)
    (v : L.reserve (empty (Cell.length d)) s ((t+Cell.length d)*Stage.slotsPerUpdate d.1) b) :
    let z := run g ((d,e),s)
    ∃ b', Stored d L z.1 t b' ∧ Fresh z.1 (Cell.length d) ∧
      z.2+b' ≤ b+price A J*(Cell.length d+1) := by
  have init : Stored d L (empty (Cell.length d),Geo.blank (2*Cell.count d.1),s)
      (t+Cell.length d) b := ⟨Ready.empty _,Cache.empty _ _ _,v⟩
  obtain ⟨b',ok,fresh,cost⟩ := fill_spec m h rfl init
  simp only [run,Cost.bind,Seed.init,code.value,blank]
  refine ⟨b',ok,fresh,?_⟩
  have ub := h.2 d
  have lg : Cell.length d*(A+2+2) ≤ price A J*Cell.length d :=
    (Nat.mul_comm ..).trans_le (Nat.mul_le_mul_right _ (by unfold price; omega))
  rw [Nat.mul_succ]
  unfold price at *
  omega

end GMP.Near.Reps.Seed
