import GMP.Near.Route.Fixed

/-!
# Detecting the admissible descriptors and their four neighbors
-/

namespace GMP.Near.Route

open GMP.Cost GMP.Near.Sample GMP.Near.Virtual GMP.Near.Jump GMP.Near.Fixed

def admissible (y : Frame × Code) :=
  let x := y.1
  let q := y.2
  let v := q.1
  let tag := q.2.1
  let k := q.2.2.1
  let d := q.2.2.2
  let i := x.id v
  decide (0 < i) &&
    (if tag = 0 then decide (k = 0) && decide (d = 0) else
     if tag = 1 then decide (k = 0) && decide (d ≤ 1) && decide (x.N < i) else
     let p := powerKey (x.D,k)
     let l := x.dep v
     decide (k ≤ 36) && decide (d ≤ x.D) &&
       (if tag = 4 then decide (2 ≤ d) && decide (0 < l%p) && decide ((d-1)*p ≤ l)
        else decide (l%p = 0) && decide (d*p ≤ l) &&
          ((decide (tag = 2) && decide (0 < d)) || (decide (tag = 3) && decide (2 ≤ d)))))

def eqCode (y : Code × Code) :=
  decide (y.1.1 = y.2.1) && decide (y.1.2.1 = y.2.2.1) &&
    decide (y.1.2.2.1 = y.2.2.2.1) && decide (y.1.2.2.2 = y.2.2.2.2)

def appears (y : Quad × Code) :=
  eqCode (y.2,y.1.1) || eqCode (y.2,y.1.2.1) || eqCode (y.2,y.1.2.2.1) || eqCode (y.2,y.1.2.2.2)

def test (y : Frame × Code × Code) :=
  let x := y.1
  let p := y.2.1
  let q := y.2.2
  admissible (x,p) && admissible (x,q) &&
    appears (outputList (x,p),q) && appears (inputList (x,q),p)

variable {F : Type} [Field F] [DecidableEq F]

def admitsFormula : Formula F admissible := by fixed_formula [powerFormula (F := F)]
def equalFormula : Formula F eqCode := by fixed_formula
def appearsFormula : Formula F appears := by fixed_formula [equalFormula (F := F)]
def testFormula : Formula F test := by
  fixed_formula [admitsFormula (F := F),outputFormula (F := F),inputFormula (F := F),
    appearsFormula (F := F)]

variable {x : Frame} {R K v u k d : ℕ} {p q : Code}

theorem Good.admits (h : Good x p) : admissible (x,p) = true := by
  have pos : 0 < x.id p.1 := Nat.pos_of_ne_zero h.live
  cases h with
  | full live => simp [admissible,Route.full] at pos ⊢; exact decide_eq_true pos
  | term live big =>
    simp only [Route.term] at pos
    simp [admissible,Route.term,pos,big,Bool.toNat_le]
  | band a =>
    have aligned : x.dep _ % x.D^_ = 0 := a.aligned
    simp only [Route.band] at pos
    simp [admissible,Route.band,pos,a.scale,a.low,a.high,a.fit,aligned,powerKey]
  | spine a wide =>
    have aligned : x.dep _ % x.D^_ = 0 := a.aligned
    simp only [Route.spine] at pos
    simp [admissible,Route.spine,pos,a.scale,wide,a.high,a.fit,aligned,powerKey]
  | relay a =>
    have rem : 0 < x.dep _ % x.D^_ := a.pos
    simp only [Route.relay] at pos
    simp [admissible,Route.relay,pos,a.scale,a.low,a.high,a.fit,rem,powerKey]

theorem admitted (yes : admissible (x,p) = true) : Good x p := by
  obtain ⟨v,m,k,d⟩ := p
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨pos,yes⟩ := yes
  have live : Live x.a v := pos.ne'
  split at yes
  next eq =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨rfl,rfl⟩ := yes
    subst m
    exact .full live
  split at yes
  next eq =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨⟨rfl,le⟩,big⟩ := yes
    subst m
    have which : d = 0 ∨ d = 1 := by omega
    rcases which with rfl|rfl
    · exact .term (b := false) live big
    exact .term (b := true) live big
  simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨scale,high⟩,ok⟩ := yes
  simp only [powerKey,ite_eq_left scale] at ok
  split at ok
  next eq =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    subst m
    exact .relay ⟨live,scale,ok.1.1,high,ok.1.2,ok.2⟩
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨align,fit⟩,⟨rfl,lo⟩|⟨rfl,lo⟩⟩
  · exact .band ⟨live,scale,lo,high,align,fit⟩
  exact .spine ⟨live,scale,by omega,high,align,fit⟩ lo

theorem good_iff : admissible (x,p) = true ↔ Good x p := ⟨admitted,Good.admits⟩

theorem equal_iff : eqCode (p,q) = true ↔ p = q := by
  simp [eqCode,Prod.ext_iff,and_assoc]

theorem appears_iff {L : Quad} : appears (L,p) = true ↔ listed L p := by
  simp only [appears,Bool.or_eq_true,equal_iff,listed,or_assoc]

theorem test_iff : test (x,p,q) = true ↔ Feeds x p q := by
  simp only [test,Bool.and_eq_true,good_iff,appears_iff]
  constructor
  · rintro ⟨⟨⟨a,b⟩,out⟩,inc⟩
    rw [a.output] at out
    rw [b.input] at inc
    exact ⟨a,b,out,inc⟩
  intro e
  exact ⟨⟨⟨e.source,e.target⟩,by rw [e.source.output]; exact e.reaches⟩,
    by rw [e.target.input]; exact e.receives⟩

end GMP.Near.Route
