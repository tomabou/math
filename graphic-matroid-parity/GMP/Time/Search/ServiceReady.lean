import GMP.Time.Search.ServiceUpdates
import GMP.Time.Search.Interface

/-!
# Exposure and commitment policies for the two exact orders
-/

namespace GMP.Search.Service

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Purse Phase

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B B' : District.Book}
  {V V' : Calendar.Clock X} {k n m i j h p tag c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t T : Body n m} {f f' : Chart n m} {q q' : Change.Core}
  {D D' : Shelf GrowKey} {J J' : Shelf JoinKey} {z : Station (Store X)} {o : Change.Order}

theorem policy_low (lib : GMP.Search.Desk.Library X)
    (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ) :
    Policy (lowDock lib) G s k (Core.lowerGrid G.matrix s k)
      (Match lib G s 1 k) (reserve lib G s) (Cart.budget n) := by
  refine ⟨fun _ w => w.valid,?_,?_⟩
  · intro z w _
    obtain ⟨p,a⟩ := w
    cases a with
    | low rows l =>
      refine ⟨rfl,?_,rfl,⟨_,.low rows l⟩,?_⟩
      · exact ⟨l.w.scan.clean.bound,l.w.scan.clean.order,l.w.scan.clean.head⟩
      have t : ∀ j b : ℕ, 0+0+j ≤ j+b := by omega
      exact t _ _
  intro z key T o q' c f₀ w r _ head done prev eff
  obtain ⟨p,a,price⟩ := w.choose
  cases a with
  | low rows l =>
    obtain ⟨h,j⟩ := key
    obtain ⟨g,e⟩ := Motions.actual l.book.archive.board.hs l.book.archive.ready prev r.free eff
    exact update_low rows l price r head done e

theorem policy_high (lib : GMP.Search.Desk.Library X)
    (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ) :
    Policy (highDock lib) G s k (Core.upperGrid G.matrix s k)
      (Match lib G s 2 k) (reserve lib G s) (Cart.budget n) := by
  refine ⟨fun _ w => w.valid,?_,?_⟩
  · intro z w _
    obtain ⟨p,a⟩ := w
    cases a with
    | high rows l =>
      refine ⟨rfl,?_,rfl,⟨_,.high rows l⟩,?_⟩
      · exact ⟨l.wind.clean.bound,l.wind.clean.order,l.wind.clean.head⟩
      have t : ∀ j b : ℕ, 0+0+j ≤ j+b := by omega
      exact t _ _
  intro z key T o q' c f₀ w r pos head done prev eff
  obtain ⟨p,a,price⟩ := w.choose
  cases a with
  | high rows l =>
    obtain ⟨h,i,j⟩ := key
    obtain ⟨g,e⟩ := Motions.actual l.book.archive.board.hs l.book.archive.ready prev
      (fun d a b v => (Nat.le_succ k).trans (r.free d a b v)) eff
    exact update_high rows l price r pos head done e

end GMP.Search.Service

/-!
# Crossing the boundaries with retained station credit
-/

namespace GMP.Search.Service

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Purse Phase

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B B' : District.Book}
  {V V' : Calendar.Clock X} {k n m i j h p tag c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t T : Body n m} {f f' : Chart n m} {q q' : Change.Core}
  {D D' : Shelf GrowKey} {J J' : Shelf JoinKey} {z : Station (Store X)} {o : Change.Order}

attribute [local irreducible] Cart.beginLow Cart.beginHigh

theorem enter (seed : Seed X) (rows : Rows G s q)
    (a : Before lib E B V G s k t f q)
    (r : (machine G.matrix s).Ready (valid G.matrix s) k t)
    (price : reserve lib G s (sat G s E j q B V tag i D J) =
      hold lib E B V t (toll n m)) :
    let z := sat G s E j q B V tag i D J
    let u := (plant lib seed).enter.run (k,z)
    u.1.core = z.core ∧ Match lib G s 1 k u.1 ∧
      u.2+reserve lib G s u.1 ≤ reserve lib G s z + Cart.budget n := by
  obtain ⟨V',i',D',c,b,l,v⟩ := Cart.beginLow_spec a r
  obtain ⟨ma,le⟩ := (low (J:=J) rows l).funded
  have y : (plant lib seed).enter.run (k,sat G s E j q B V tag i D J) =
      (sat G s E k q B V' 1 i' D' J,c+1) :=
    Cabin.enter_eq (j:=j) (b:=tag) (i:=i) (D:=D) b
  dsimp only
  rw [y,price]
  exact ⟨rfl,ma,by dsimp only; unfold Cart.budget; omega⟩

theorem bridge (seed : Seed X) (p : Schedule.Compact n m)
    (w : Match lib G s 1 k z)
    (r : (machine G.matrix s).Grown (valid G.matrix s) k (z.view G s)) :
    let u := (plant lib seed).bridge.run z
    u.1.core = z.core ∧ Match lib G s 2 k u.1 ∧
      u.2+reserve lib G s u.1 ≤ reserve lib G s z + Cart.budget n := by
  obtain ⟨_,a,price⟩ := w.choose
  cases a with
  | @low E B V _ f q i D J rows a =>
    obtain ⟨V',J',c,b,l,v⟩ := Cart.beginHigh_spec p a r
    obtain ⟨ma,le⟩ := (high (D:=D) rows l).funded
    have y : (plant lib seed).bridge.run (sat G s E k q B V 1 i D J) =
        (sat G s E k q B V' 2 0 D J',c+1) :=
      Cabin.bridge_eq (b:=1) (i:=i) (J:=J) b
    rw [y,price]
    exact ⟨rfl,ma,by dsimp only; unfold Cart.budget; omega⟩

end GMP.Search.Service

/-!
# The actual calendar implements all ordered search transitions
-/

namespace GMP.Search.Service

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Purse Phase

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B B' : District.Book}
  {V V' : Calendar.Clock X} {k n m i j h p tag c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t T : Body n m} {f f' : Chart n m} {q q' : Change.Core}
  {D D' : Shelf GrowKey} {J J' : Shelf JoinKey} {z : Station (Store X)} {o : Change.Order}

theorem initial (seed : Seed X) (w : start lib G s k z)
    (r : (machine G.matrix s).Ready (valid G.matrix s) k (z.view G s)) :
    let u := (plant lib seed).enter.run (k,z)
    u.1.core = z.core ∧ Match lib G s 1 k u.1 ∧
      u.2+reserve lib G s u.1 ≤ reserve lib G s z + Cart.budget n := by
  cases k with
  | zero =>
    change Match lib G s 0 0 z at w
    obtain ⟨_,a,price⟩ := w.choose
    cases a with
    | zero rows a => exact enter seed rows a r price
  | succ k =>
    change Match lib G s 2 k z at w
    obtain ⟨_,a,price⟩ := w.choose
    cases a with
    | high rows a =>
      obtain ⟨b,suffix⟩ := Phase.advance a r
      rw [empty_upper suffix] at price
      exact enter seed rows b r price

noncomputable def agenda (lib : GMP.Search.Desk.Library X) (seed : Seed X)
    (p : Schedule.Compact n m) (hs : UMP.Independent G.matrix s) :
    Agenda (plant lib seed) G s where
  independent := hs
  before := start lib G s
  lower := Match lib G s 1
  upper := Match lib G s 2
  reserve := reserve lib G s
  budget := Cart.budget n
  low := policy_low lib G s
  high := policy_high lib G s
  enter _ _ w r := initial seed w r
  bridge _ _ w r := bridge seed p w r
  advance _ _ w _ := w
  discovery _ _ w r := by
    obtain ⟨_,a⟩ := w
    cases a with
    | low rows b => exact Phase.discovery b r
  contact _ _ w r := by
    obtain ⟨_,a⟩ := w
    cases a with
    | high rows b => exact ⟨_,b.book.archive.ready,Phase.contact b r⟩

theorem release {seed : Seed X} {p : Schedule.Compact n m} {hs : UMP.Independent G.matrix s}
    (w : (agenda lib seed p hs).active z) :
    z.Sound G s ∧ (plant lib seed).release.run z = ((GMP.Outer.board G s,z.core),0) ∧
      Rows G s z.core := by
  obtain ⟨k,a|⟨_,b⟩|⟨_,b⟩⟩ := w
  · cases k with
    | zero => obtain ⟨_,b⟩ := (show Match lib G s 0 0 z from a); exact b.release
    | succ k => obtain ⟨_,b⟩ := (show Match lib G s 2 k z from a); exact b.release
  · exact b.release
  exact b.release

end GMP.Search.Service

/-!
# From startup to all four sparse search methods
-/

namespace GMP.Search.Service

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Purse Phase

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B B' : District.Book}
  {V V' : Calendar.Clock X} {k n m i j h p tag c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t T : Body n m} {f f' : Chart n m} {q q' : Change.Core}
  {D D' : Shelf GrowKey} {J J' : Shelf JoinKey} {z : Station (Store X)} {o : Change.Order}

variable {seed : Seed X} {C : ℕ}

def Works (lib : GMP.Search.Desk.Library X) (seed : Seed X) (C : ℕ) :=
  ∀ {n m : ℕ}, Schedule.Compact n m → ∀ (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m),
    UMP.Independent G.matrix s →
    let z := (Change.boot (GMP.Outer.board G s)).1
    let t := Ordered.Input.initial G.matrix s
    ∃ E B V c, seed.run z = (sat G s E 0 z.2.2 B V 0 0 (#[],0) (#[],0),c) ∧
      Before lib E B V G s 0 t Physical.unit z.2.2 ∧
      c+hold lib E B V t (toll n m) ≤ C*m*Time.width n

theorem dayPrice (C : ℕ) (hn : 0 < n) :
    (Cart.budget n : ℝ) ≤ (↑(C+1500000 : ℕ))*Time.scale n (1/4) := by
  have v : Cart.budget n ≤ (500000:ℕ)*Radix.radix n := by
    have := Radix.pos n
    unfold Cart.budget Calendar.fee
    omega
  have x : (Cart.budget n : ℝ) ≤ 500000*Radix.radix n := by exact_mod_cast v
  push_cast
  nlinarith [Radix.price hn,mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (Time.scale_nonneg n (1/4))]

theorem funded (a : Works lib seed C) (size : Schedule.Compact n m)
    (hs : UMP.Independent G.matrix s) :
    (agenda lib seed size hs).Funded (C+1500000) := by
  constructor
  · obtain ⟨E,B,V,c,eq,y,b⟩ := a size G s hs
    obtain ⟨h,r⟩ := (first (by rfl) y).funded
    have e := Nat.mul_le_mul_right (Time.width n) (Nat.mul_le_mul_right m (Nat.le_add_right C 1500000))
    change let z := (Change.boot (GMP.Outer.board G s)).1
           let u := seed.run z
           u.1.core = z.2.2 ∧ start lib G s 0 u.1 ∧
             u.2 + reserve lib G s u.1 ≤ (C+1500000)*m*Time.width n
    dsimp only
    rw [eq]
    exact ⟨rfl,h,(Nat.add_le_add_left r _).trans (b.trans e)⟩
  · intro z w
    obtain ⟨sound,eq,rows⟩ := release w
    rw [eq]
    exact ⟨sound,rfl,rows,Nat.zero_le _⟩
  exact dayPrice C size.npos

theorem correct (a : Works lib seed C) (size : Schedule.Compact n m)
    (G : Instance (Fin n) (Fin m)) :
    Schedule.Correct (plant lib seed).methods n m G (Plant.coefficient (C+1500000)) := by
  have w : (plant lib seed).Working (C+1500000) G := fun _ hs => ⟨_,funded a size hs⟩
  exact w.correct size

end GMP.Search.Service

