import GMP.Near.Color.Balance
import GMP.Near.Union.Interface

/-!
# Selecting the smaller source and returning the surviving name
-/

namespace GMP.Near.Color

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev State := Pass.Data
abbrev Task (E : Type) := E × ℕ × ℕ × ℕ

variable {E S : Type}

def choose (x : Task E × State S) : Pass.Plan :=
  let n := x.1.2.1
  let c := x.1.2.2.1
  let d := x.1.2.2.2
  let i := slot n c 0
  let j := slot n d 0
  let a := Geo.read (x.2.1,i)
  let b := Geo.read (x.2.1,j)
  if a ≤ b then (n,c,d,a,b) else (n,d,c,b,a)

def choice : Formula Bit (choose (E := E) (S := S)) := by fixed_formula [Geo.readFormula]

def merge (g : Brush E S) (x : Task E × State S) :=
  Cost.bind (choice.run x) fun d =>
    let y := Pass.run g ((x.1.1,d),x.2)
    ((y.1,d.2.2.1),y.2)

theorem checkedMerge (g : Brush E S) : Checked Bit (fun x => keep x.1 (merge g x)) := by
  have pre : Move Bit (fun x : (Task E × State S) × Pass.Plan =>
      (x.1.1.2,(x.1.1.1,x.2),x.1.2)) := by certify_cost
  have post : Move Bit (fun v : (ℕ × ℕ × ℕ) × Pass.Job E × State S =>
      ((v.2.1.1,v.1),v.2.2,v.2.1.2.2.2.1)) := by certify_cost
  exact letKeep choice.check (.output (.input pre (.frame (Pass.checked g))) post)

def weightOf (g : Brush E S) (n h : ℕ) (s : State S) := debt n h s.1 (g.hue s.2)

structure Ready (g : Brush E S) (R : Reserve S) (n h : ℕ) (s : State S) (v : ℕ) : Prop where
  classes : Classes n s.1 (g.hue s.2)
  state : R s.2 (weightOf g n h s) v

def United (n : ℕ) (s u : Hue) (x y k : ℕ) :=
  (k = y ∧ Changed n s u x y) ∨ (k = x ∧ Changed n s u y x)

structure Rate (g : Brush E S) (C : ℕ) : Prop where
  pass : Pass.Bounds g C
  head : ∀ x : Task E × State S, (choice.run x).2 ≤ C

theorem rate (g : Brush E S) : ∃ C, Rate g C := by
  obtain ⟨A,a⟩ := Pass.bounded g
  obtain ⟨B,b⟩ := (choice (E := E) (S := S)).bounded
  refine ⟨A+B,⟨?_,?_,?_⟩,fun _ => (b _).trans (Nat.le_add_left _ _)⟩
  · exact fun _ => (a.read _).trans (Nat.le_add_right _ _)
  · exact fun _ => (a.check _).trans (Nat.le_add_right _ _)
  exact fun _ => (a.close _).trans (Nat.le_add_right _ _)

def fee (A C : ℕ) := A+4*C+44

variable {g : Brush E S} {R : Reserve S} {e : E} {s : State S}
  {n h a b i k v A C : ℕ}

theorem raise {x y W z q : ℕ} (paid : x+q*y+1 ≤ W+q*z) (less : y < z)
    (small : i ≤ C) (eq : q = A+3*C+43) :
    i+x+1+fee A C*y ≤ W+fee A C*z := by
  have mul := Nat.mul_le_mul_left (C+1) (show y+1 ≤ z from less)
  rw [Nat.mul_succ] at mul
  rw [show fee A C = q+(C+1) by unfold fee; omega,Nat.add_mul q (C+1) y,Nat.add_mul q (C+1) z]
  omega

theorem oriented (v : Task E × State S) :
    ∃ a b, (choice.run v).1 = Pass.plan v.1.2.1 v.2.1 a b ∧
      mass v.1.2.1 v.2.1 a ≤ mass v.1.2.1 v.2.1 b ∧
      ((a,b) = v.1.2.2 ∨ (b,a) = v.1.2.2) := by
  rw [choice.value]
  let n := v.1.2.1
  let p := v.2.1
  let a := v.1.2.2.1
  let b := v.1.2.2.2
  change ∃ i j, (if mass n p a ≤ mass n p b then Pass.plan n p a b else Pass.plan n p b a) = _ ∧ _
  split
  · exact ⟨a,b,rfl,by assumption,Or.inl rfl⟩
  exact ⟨b,a,rfl,le_of_not_ge (by assumption),Or.inr rfl⟩

end GMP.Near.Color

namespace GMP.Near.Color

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

def Occurs (n : ℕ) (s : Hue) (a : ℕ) := 0 < a ∧ ∃ i < n, s i = a

variable {E S : Type} {g : Brush E S} {R : Reserve S} {e : E} {s : State S}
  {n h a b i k v A C : ℕ}

theorem Occurs.mass_pos {p : Sparse} {u : Hue} (x : Occurs n u a) (ok : Classes n p u) :
    a ≤ n ∧ 0 < mass n p a := by
  obtain ⟨pos,i,lt,rfl⟩ := x
  exact ⟨ok.bound i lt,ok.positive lt pos⟩

theorem merge_spec (price : Rate g C) (law : Law n g e R A) (limit : n ≤ 2^h)
    (old : Ready g R n h s v) (x : Occurs n (g.hue s.2) a) (y : Occurs n (g.hue s.2) b)
    (ne : a ≠ b) :
    let z := merge g ((e,n,a,b),s)
    ∃ w, Ready g R n h z.1.1 w ∧ United n (g.hue s.2) (g.hue z.1.1.2) a b z.1.2 ∧
      weightOf g n h z.1.1 < weightOf g n h s ∧
      z.2+w+fee A C*weightOf g n h z.1.1 ≤ v+fee A C*weightOf g n h s := by
  obtain ⟨u,d,eq,smaller,order⟩ := oriented ((e,n,a,b),s)
  change (u,d) = (a,b) ∨ (d,u) = (a,b) at order
  have good : Occurs n (g.hue s.2) u ∧ Occurs n (g.hue s.2) d ∧ u ≠ d := by
    rcases order with eq|eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨x,y,ne⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨y,x,ne.symm⟩
  obtain ⟨lu,pos⟩ := good.1.mass_pos old.classes
  have ld := (good.2.1.mass_pos old.classes).1
  have valid : Pass.Allowed n s.1 (g.hue s.2) u d :=
    ⟨old.classes,lu,ld,good.2.2,good.1.1⟩
  obtain ⟨w,ready,cost,m,changed,lt⟩ := Pass.paid price.pass law valid smaller pos limit old.state
  have pay := raise (A := A) cost lt (price.head ((e,n,a,b),s)) rfl
  simp only [merge,Cost.bind,eq]
  refine ⟨w,⟨m,ready⟩,?_,lt,?_⟩
  · rcases order with eq|eq
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact Or.inl ⟨rfl,changed⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact Or.inr ⟨rfl,changed⟩
  rw [Nat.add_right_comm _ 1 w, Nat.add_assoc _ _ w]
  exact pay

def erase (g : Brush E S) (v : (E × ℕ) × State S) :=
  keep v.2.1 (g.run ((v.1.1,v.1.2,0),v.2.2))

theorem checkedErase (g : Brush E S) : Checked Bit (fun v => keep v.1 (erase g v)) := by
  have pre : Move Bit (fun v : (E × ℕ) × State S =>
      (v.2.1,(v.1.1,v.1.2,(0 : ℕ)),v.2.2)) := by certify_cost
  have post : Move Bit (fun x : Sparse × Request E × S =>
      ((x.2.1.1,x.2.1.2.1),x.1,x.2.2)) := by certify_cost
  exact .output (.input pre (.frame g.check)) post

theorem erase_spec (law : Law n g e R A) (old : Ready g R n h s v)
    (hi : i < n) (pos : 0 < g.hue s.2 i) (C : ℕ) :
    let z := erase g ((e,i),s)
    ∃ w, Ready g R n h z.1 w ∧ Erase n (g.hue s.2) (g.hue z.1.2) i ∧
      weightOf g n h z.1 < weightOf g n h s ∧
      z.2+w+fee A C*weightOf g n h z.1 ≤ v+fee A C*weightOf g n h s := by
  have active := mem_pending.mpr ⟨hi,pos⟩
  have cnt := Finset.card_pos.mpr ⟨i,active⟩
  have gt : 0 < weightOf g n h s := Nat.add_pos_left cnt _
  let t := weightOf g n h s - 1
  have eq : weightOf g n h s = t+1 := by unfold t; omega
  have start := old.state
  rw [eq] at start
  obtain ⟨w,state,cost,effect⟩ := law.act _ _ _ start i hi 0 (Nat.zero_le _)
  let z := erase g ((e,i),s)
  have effect' : Erase n (g.hue s.2) (g.hue z.1.2) i := effect
  have smaller : weightOf g n h z.1 < weightOf g n h s := effect'.less hi pos
  have paid := Nat.mul_le_mul_left (fee A C)
    (show weightOf g n h z.1+1 ≤ weightOf g n h s from smaller)
  rw [Nat.mul_succ] at paid
  have le : A ≤ fee A C := by unfold fee; omega
  change z.2+w ≤ v+A at cost
  exact ⟨w,⟨effect'.correct old.classes,law.trim _ _ _ _ state (show weightOf g n h z.1 ≤ t by omega)⟩,
    effect',smaller,show z.2+w+fee A C*weightOf g n h z.1 ≤ _ by omega⟩

end GMP.Near.Color

/-!
# Local color refinement

A positive local color may name both deleted and pending rows.
Every pending row has positive local color, and each positive
class lies in one global color class. Thus only one new local
class need be excluded after a rejected candidate.
-/

namespace GMP.Near.Color

structure Profile where
  n : ℕ
  h : ℕ
  name : ℕ → ℕ
  live : ℕ → Prop
  tint : ℕ → ℕ
  permits : ℕ → Prop
  accepts : ℕ → Prop

namespace Profile

structure Refines (u : Profile) (s : Hue) : Prop where
  positive : ∀ i < u.n, u.live i → 0 < s i
  single : ∀ i < u.n, ∀ j < u.n, 0 < s i → s i = s j → u.tint i = u.tint j

def excluded (u : Profile) (s : Hue) (x : ℕ) :=
  x = 0 ∨ 0 < x ∧ ∃ i < u.n, s i = x ∧ ¬u.permits (u.tint i)

def localHit (u : Profile) (s : Hue) (x i : ℕ) :=
  i < u.n ∧ 0 < s i ∧ s i ≠ x ∧ u.accepts i

def globalHit (u : Profile) (a : ℕ) :=
  ∃ i < u.n, u.name i = a ∧ u.live i ∧ u.permits (u.tint i) ∧ u.accepts i

variable {u : Profile} {s t : Hue} {i j x y b : ℕ}

theorem Refines.erase (h : u.Refines s) (m : Erase u.n s t i) (gone : ¬u.live i) :
    u.Refines t := by
  refine ⟨?_,?_⟩
  · intro j hj live
    have ne : j ≠ i := by rintro rfl; exact gone live
    rw [m _ hj,ite_eq_right ne]
    exact h.positive _ hj live
  intro j hj l hl pos eq
  rw [m _ hj] at pos eq
  rw [m _ hl] at eq
  split_ifs at pos eq <;> first | omega | exact h.single _ hj _ hl pos eq

theorem excluded.bad (h : u.excluded s x) (g : u.Refines s) (hi : i < u.n) (pos : 0 < x)
    (eq : s i = x) : ¬u.permits (u.tint i) := by
  obtain ⟨_,j,hj,yes,bad⟩ := h.resolve_left pos.ne'
  rw [g.single _ hi _ hj (eq.symm ▸ pos) (eq.trans yes.symm)]
  exact bad

theorem excluded.miss (h : u.excluded s x) (g : u.Refines s)
    (no : Union.Result (u.localHit s x) 0) : Union.Result u.globalHit 0 := by
  simp only [Union.Result,ite_true] at no ⊢
  rintro _ ⟨j,hj,_,live,yes,ok⟩
  have pos := g.positive j hj live
  exact no j ⟨hj,pos,fun e => h.bad g hj (e ▸ pos) e yes,ok⟩

theorem localHit.accept (h : u.localHit s x i) (live : u.live i) (ok : u.permits (u.tint i)) :
    Union.Result u.globalHit (u.name i+1) := by
  simp only [Union.Result,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  exact ⟨i,h.1,rfl,live,ok,h.2.2.2⟩

theorem localHit.stale (h : u.localHit s x i) (old : u.excluded s x) (m : Erase u.n s t i) :
    u.excluded t x := by
  rcases old with zero|⟨pos,j,hj,e,bad⟩
  · exact Or.inl zero
  have ne : j ≠ i := by rintro rfl; exact h.2.2.1 e
  exact Or.inr ⟨pos,j,hj,(m _ hj).trans ((ite_eq_right ne).trans e),bad⟩

theorem excluded.occurs (h : u.excluded s x) (ne : x ≠ 0) : Occurs u.n s x := by
  obtain ⟨pos,i,hi,e,_⟩ := h.resolve_left ne
  exact ⟨pos,i,hi,e⟩

theorem localHit.excluded (h : u.localHit s x i) (bad : ¬u.permits (u.tint i)) :
    u.excluded s (s i) := Or.inr ⟨h.2.1,i,h.1,rfl,bad⟩

end Profile
end GMP.Near.Color

namespace GMP.Near.Color.Profile

def Unique (u : Profile) :=
  ∀ a b, ¬u.permits a → ¬u.permits b → a = b

variable {u : Profile} {s t : Hue} {i j x y b : ℕ}

theorem Refines.changed (g : u.Refines s) (one : u.Unique) (old : u.excluded s x)
    (other : u.excluded s y) (hx : 0 < x) (hy : 0 < y) (m : Changed u.n s t x y) :
    u.Refines t := by
  refine ⟨?_,?_⟩
  · intro i hi live
    rw [m _ hi]
    split
    · exact hy
    exact g.positive _ hi live
  intro i hi j hj pos eq
  rw [m _ hi] at pos eq
  rw [m _ hj] at eq
  by_cases a : s i = x
  · rw [ite_eq_left a] at eq
    by_cases b : s j = x
    · exact g.single _ hi _ hj (a.symm ▸ hx) (a.trans b.symm)
    rw [ite_eq_right b] at eq
    exact one _ _ (old.bad g hi hx a) (other.bad g hj hy eq.symm)
  rw [ite_eq_right a] at eq pos
  by_cases b : s j = x
  · rw [ite_eq_left b] at eq
    exact one _ _ (other.bad g hi hy eq) (old.bad g hj hx b)
  rw [ite_eq_right b] at eq
  exact g.single _ hi _ hj pos eq

theorem excluded.changed (other : u.excluded s y) (hy : 0 < y)
    (m : Changed u.n s t x y) : u.excluded t y := by
  obtain ⟨_,i,hi,eq,bad⟩ := other.resolve_left hy.ne'
  refine Or.inr ⟨hy,i,hi,?_,bad⟩
  rw [m _ hi,eq]
  split <;> rfl

theorem localHit.unite (h : u.localHit s x i) (old : u.excluded s x) (g : u.Refines s)
    (one : u.Unique) (bad : ¬u.permits (u.tint i)) (hx : 0 < x)
    (m : United u.n s t x (s i) b) :
    u.Refines t ∧ u.excluded t b ∧ 0 < b := by
  have other := h.excluded bad
  have hy := h.2.1
  rcases m with ⟨rfl,m⟩|⟨rfl,m⟩
  · exact ⟨g.changed one old other hx hy m,other.changed hy m,hy⟩
  exact ⟨g.changed one other old hy hx m,old.changed hx m,hx⟩

theorem Refines.revise {v : Profile} (h : u.Refines s)
    (count : v.n = u.n) (active : ∀ i, v.live i → u.live i)
    (merge : ∀ i j, u.tint i = u.tint j → v.tint i = v.tint j) : v.Refines s := by
  refine ⟨?_,?_⟩
  · intro i hi live
    exact h.positive _ (hi.trans_eq count) (active _ live)
  intro i hi j hj pos eq
  exact merge i j (h.single _ (hi.trans_eq count) _ (hj.trans_eq count) pos eq)

end GMP.Near.Color.Profile
