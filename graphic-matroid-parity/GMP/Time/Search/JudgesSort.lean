import GMP.Time.Search.CalendarTick
import GMP.Time.Search.ScreenApply
import GMP.Time.Search.Interface

/-!
# Filtering raw signals against the mutable HI directory
-/

namespace GMP.Search.Judges

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule

variable {k n m b r i j h c w : ℕ} {q : Change.Core} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : Body n m} {f : Chart n m} {x y : Node n m}

abbrev Env := Schedule.Clock × ℕ × ℕ

def lowerProbe (z : Env × ℕ) : Run Screen.Record :=
  Cost.bind (Cost.sub z.1.2.2 1) fun u =>
  Cost.bind (Cost.mod u z.1.2.1) fun i =>
  Cost.bind (Cost.sub z.2 1) fun j =>
  Cost.bind (Core.testLower (z.1.1,i,j)) fun p =>
  Cost.bind (Core.target (z.1.1.2,j)) fun g =>
  ret (p,g,j)

def upperProbe (z : Env × Street.Pair) : Run Screen.Record :=
  Cost.bind (Cost.sub z.1.2.2 1) fun u =>
  Cost.bind (Cost.div u z.1.2.1) fun h =>
  Cost.bind (Cost.mod u z.1.2.1) fun i =>
  Cost.bind (Cost.sub z.2.2 1) fun v =>
  Cost.bind (Cost.mod v z.1.2.1) fun j =>
  Cost.bind (Core.testUpper (z.1.1,h,i,j)) fun p =>
  Cost.bind (Core.joinEnds (z.1.1,h,i,j)) fun a =>
  Cost.bind (Climb.Guide.look (z.1.1.2.guide,a.2)) fun g =>
  ret (p,g.1,j)

def growJudge : Screen.Judge Env ℕ where
  probe := lowerProbe
  default := 0
  checked := by certify_cost [Core.testLower_checked,Core.target_checked]
  scalar := .index
  price z := by
    have := Core.testLower_cost (z.1.1,Relay.ordinal z.1.2.1 z.1.2.2,z.2-1)
    simp only [lowerProbe,Cost.bind,Cost.sub,Cost.mod,Core.target,Cost.read,ret,Relay.ordinal] at *
    omega

def joinJudge : Screen.Judge Env Street.Pair where
  probe := upperProbe
  default := (0,0)
  checked := by certify_cost [Core.testUpper_checked,Core.joinEnds_checked,Climb.Guide.look_checked]
  scalar := .pair .index .index
  price z := by
    let a := (z.1.1,Relay.height z.1.2.1 z.1.2.2,Relay.ordinal z.1.2.1 z.1.2.2,
      Relay.ordinal z.1.2.1 z.2.2)
    have u := Core.testUpper_cost a
    have v := Core.joinEnds_cost a
    simp only [upperProbe,Cost.bind,Cost.sub,Cost.div,Cost.mod,ret,Climb.Guide.look_eq,
      a,Relay.ordinal,Relay.height] at *
    omega

def lowerKey (z : Env × ℕ) : Run GrowKey :=
  Cost.bind (Cost.sub z.1.2.2 1) fun u =>
  Cost.bind (Cost.mod u z.1.2.1) fun i =>
  ret (i,z.2)

def upperKey (z : Env × ℕ) : Run JoinKey :=
  Cost.bind (Cost.sub z.1.2.2 1) fun u =>
  Cost.bind (Cost.div u z.1.2.1) fun h =>
  Cost.bind (Cost.mod u z.1.2.1) fun i =>
  ret (h,i,z.2)

def growFormat : Screen.Formatter Env GrowKey where
  build := lowerKey
  blank := growKey 0 0
  checked := by certify_cost
  scalar := .pair .index .index
  price _ := by exact (by decide : 4 ≤ 15)

def joinFormat : Screen.Formatter Env JoinKey where
  build := upperKey
  blank := joinKey 0 0 0
  checked := by certify_cost
  scalar := .pair .index (.pair .index .index)
  price _ := by exact (by decide : 6 ≤ 15)

end GMP.Search.Judges

/-!
# Interpreting block names and defending all sparse addresses
-/

namespace GMP.Search.Judges

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule

variable {k n m b r i j h c w : ℕ} {q : Change.Core} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : Body n m} {f : Chart n m} {x y : Node n m}

def lowerGroup (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (z : GrowKey) :=
  (((config G.matrix s).input[(ofLex z).2]?).map num).getD 0

def upperGroup (k : ℕ) (t : Body n m) (z : JoinKey) :=
  ((t.vl.read (2*k+1-(ofLex z).1) (ofLex (ofLex z).2).2).map
    (fun y => num (t.block y))).getD 0

theorem group_low (d : (config G.matrix s).input[j]? = some y) :
    lowerGroup G s (growKey i j) = num y := by
  simp only [lowerGroup,growKey,ofLex_toLex,d]; rfl

theorem group_high (d : t.vl.read (2*k+1-h) j = some y) :
    upperGroup k t (joinKey h i j) = num (t.block y) := by
  simp only [upperGroup,joinKey,growKey,ofLex_toLex,d]; rfl

theorem low_lt (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (z : GrowKey) :
    lowerGroup G s z < Tree.capacity n m := by
  unfold lowerGroup
  cases (config G.matrix s).input[(ofLex z).2]? with
  | none => simp [Tree.capacity]
  | some y => exact Names.bound y

theorem high_lt (k : ℕ) (t : Body n m) (z : JoinKey) :
    upperGroup k t z < Tree.capacity n m := by
  unfold upperGroup
  cases t.vl.read (2*k+1-(ofLex z).1) (ofLex (ofLex z).2).2 with
  | none => simp [Tree.capacity]
  | some y => exact Names.bound (t.block y)

abbrev lowerAt (b r : ℕ) (j : ℕ) := growKey (Relay.ordinal b r) j
abbrev upperAt (b r : ℕ) (j : ℕ) := joinKey (Relay.height b r) (Relay.ordinal b r) j

theorem grow_mono (b r : ℕ) : Monotone (lowerAt b r) :=
  fun _ _ h => Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,h⟩)

theorem join_mono (b r : ℕ) : Monotone (upperAt b r) :=
  fun _ _ h => Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,grow_mono b r h⟩)

variable (hs : UMP.Independent G.matrix s) (a : q.Ready G s t f)
include hs a

theorem low_iff (u : ℕ) :
    growJudge.see ((k,q),b,r) u = (true,w,j) ↔
    (Core.lowerGrid G.matrix s k).live t (lowerAt b r j) ∧ w = lowerGroup G s (lowerAt b r j) ∧
      j = u-1 := by
  change ((Core.testLower ((k,q),Relay.ordinal b r,u-1)).1,(Core.target (q,u-1)).1,u-1) = _ ↔ _
  rw [a.target_val,Prod.mk.injEq,Prod.mk.injEq,a.testLower_eq hs]
  constructor
  · rintro ⟨v,e,rfl⟩; exact ⟨v,e.symm,rfl⟩
  · rintro ⟨v,e,rfl⟩; exact ⟨v,e.symm,rfl⟩

theorem high_iff (u : Street.Pair) :
    joinJudge.see ((k,q),b,r) u = (true,w,j) ↔
    (Core.upperGrid G.matrix s k).live t (upperAt b r j) ∧ w = upperGroup k t (upperAt b r j) ∧
      j = Relay.ordinal b u.2 := by
  let h := Relay.height b r
  let i := Relay.ordinal b r
  let z := Relay.ordinal b u.2
  change ((Core.testUpper ((k,q),h,i,z)).1,
    q.guide.block (Core.joinEnds ((k,q),h,i,z)).1.2,z) = _ ↔ _
  rw [a.joinEnds_eq,Prod.mk.injEq,Prod.mk.injEq,a.testUpper_eq hs]
  have claim (p : (Core.upperGrid G.matrix s k).live t (upperAt b r z)) :
      q.guide.block (((t.vl.read (2*k+1-h) z).map num).getD 0) =
        upperGroup k t (upperAt b r z) := by
    obtain ⟨_,_,_,x,y,_,d,_⟩ := p
    change t.vl.read (2*k+1-h) z = some y at d
    rw [d,group_high d]
    exact a.directory.group.guide.models.name_eq y
  constructor
  · rintro ⟨v,e,rfl⟩; exact ⟨v,e.symm.trans (claim v),rfl⟩
  · rintro ⟨v,e,rfl⟩; exact ⟨v,(claim v).trans e.symm,rfl⟩

end GMP.Search.Judges

/-!
# Paying one comparison sort per set of external target classes
-/

namespace GMP.Search.Judges

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule

variable {k n m b r i j h c w : ℕ} {q : Change.Core} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : Body n m} {f : Chart n m} {x y : Node n m}

variable {K U : Type}

structure Batch [LinearOrder K] (live : K → Prop) (group : K → ℕ) (key : ℕ → K)
    (input : U → ℕ) (a : Array U) (A : Array K) : Prop where
  order : A.toList.Pairwise (· ≤ ·)
  active : ∀ ⦃y⦄, y ∈ A → live y
  same : ∀ ⦃y⦄, y ∈ A → ∃ j, key j = y
  count : (A.toList.map group).toFinset.card = A.size
  minimum : ∀ ⦃u⦄, u ∈ a → live (key (input u)) →
    ∃ j, key j ∈ A ∧ j ≤ input u ∧ group (key j) = group (key (input u))

variable [LinearOrder K] {live : K → Prop} {group : K → ℕ} {key : ℕ → K}
  {input : U → ℕ} {v : Env} {a : Array U} {A : Array K}

theorem run (J : Screen.Judge Env U) (F : Screen.Formatter Env K)
    (a : Array U) (v : Env) (N : ℕ)
    (codes : ∀ (u : U) w j, J.see v u = (true,w,j) ↔
      live (key j) ∧ w = group (key j) ∧ j = input u)
    (lt : ∀ z, group z < N) (d : Screen.showKey F v = key) (h : Monotone key) :
    ∃ A c, Screen.process J F (N,v,a) = ((v,A),c) ∧
      Batch live group key input a A ∧
      c ≤ 60+490*a.size+A.size*Screen.rate N := by
  have l (u : U) (_ : u ∈ a) : Screen.Legal (J.see v) N u := by
    intro p
    have e : J.see v u = (true,(J.see v u).2.1,(J.see v u).2.2) :=
      Prod.ext p rfl
    rw [((codes _ _ _).mp e).2.1]
    exact lt _
  obtain ⟨A,c,e,result,bound⟩ := Screen.process_spec F l
  rw [d] at result
  have rel ⦃w j⦄ (m : Screen.Rel (J.see v) a.toList w j) :
      live (key j) ∧ group (key j) = w := by
    obtain ⟨u,_,e'⟩ := m
    obtain ⟨g,p,_⟩ := (codes _ _ _).mp e'
    exact ⟨g,p.symm⟩
  refine ⟨_,_,e,⟨result.sorted h,?_,?_,result.count group (fun _ _ m => (rel m).2),?_⟩,bound⟩
  · intro y m
    obtain ⟨_,_,r,rfl⟩ := result.sound m
    exact (rel r).1
  · intro y m
    obtain ⟨_,j,_,p⟩ := result.sound m
    exact ⟨j,p⟩
  intro u m p
  have r : Screen.Rel (J.see v) a.toList (group (key (input u))) (input u) :=
    ⟨u,by simpa using m,(codes _ _ _).mpr ⟨p,rfl,rfl⟩⟩
  obtain ⟨j,g,n,m⟩ := result.minimum r
  exact ⟨j,g,n,(rel m).2⟩

theorem Batch.sorted (p : Batch live group key input a A) (i : ℕ) : OrderedFrom A i := by
  intro u v x y _ le mx my
  rcases le.eq_or_lt with rfl|lt
  · exact (Option.some.inj (mx.symm.trans my)).le
  obtain ⟨rx,rfl⟩ := Array.getElem?_eq_some_iff.mp mx
  obtain ⟨ry,rfl⟩ := Array.getElem?_eq_some_iff.mp my
  have l := List.pairwise_iff_getElem.mp p.order u v (by simpa using rx) (by simpa using ry) lt
  rw [Array.getElem_toList,Array.getElem_toList] at l
  exact l

end GMP.Search.Judges

/-!
# Executable scalar sorting specifications for one turn
-/

namespace GMP.Search.Judges

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule

variable {k n m b r i j h c w : ℕ} {q : Change.Core} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : Body n m} {f : Chart n m} {x y : Node n m}

abbrev Low (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (t : Body n m)
    (k b r : ℕ) (a : Array ℕ) (A : Array GrowKey) :=
  Batch ((Core.lowerGrid G.matrix s k).live t) (lowerGroup G s)
    (lowerAt b r) (fun i => i-1) a A

abbrev High (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (t : Body n m)
    (k b r : ℕ) (a : Street.Edges) (A : Array JoinKey) :=
  Batch ((Core.upperGrid G.matrix s k).live t) (upperGroup k t)
    (upperAt b r) (fun z => Relay.ordinal b z.2) a A

def low := Screen.process growJudge growFormat
def high := Screen.process joinJudge joinFormat

theorem low_checked : Checked Bit low := Screen.process_checked _ _
theorem high_checked : Checked Bit high := Screen.process_checked _ _

variable (hs : UMP.Independent G.matrix s) (a : q.Ready G s t f)
include hs a

theorem low_spec (k b r : ℕ) (v : Array ℕ) :
    ∃ A c, low (Tree.capacity n m,((k,q),b,r),v) = ((((k,q),b,r),A),c) ∧
      Low G s t k b r v A ∧
      c ≤ 60+490*v.size+A.size*Screen.rate (Tree.capacity n m) :=
  run _ _ _ _ _ (fun u _ _ => low_iff hs a u) (low_lt G s) rfl (grow_mono b r)

theorem high_spec (k b r : ℕ) (v : Street.Edges) :
    ∃ A c, high (Tree.capacity n m,((k,q),b,r),v) = ((((k,q),b,r),A),c) ∧
      High G s t k b r v A ∧
      c ≤ 60+490*v.size+A.size*Screen.rate (Tree.capacity n m) :=
  run _ _ _ _ _ (fun u _ _ => high_iff hs a u) (high_lt k t) rfl (join_mono b r)

end GMP.Search.Judges

