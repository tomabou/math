import PfaffianRecognition.OutputCost
import PITPoly

/-!
# Polynomial budgets

A proof of PBound supplies a fixed header expression computing the exact
bound from the dimensions, as well as a polynomial bound on its own run.
Both coverage parameters in the plan are independent of the dimensions.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Cost
open BoundedRank BoundedRank.Algorithm

variable {U : Type} {s N M G H X A B : U → ℕ}

local infixl:65 " +ᵖ " => PBound.add
local infixl:70 " *ᵖ " => PBound.mul

theorem poly_width (t : Plan) (m : PBound s M) : PBound s (fun x => width t (M x)) :=
  PIT.poly_limit t.base 1 m +ᵖ PIT.poly_limit t.system 2 m +ᵖ .const 1

theorem poly_input (n : PBound s N) (m : PBound s M) :
    PBound s (fun x => inputCost (N x) (M x)) := by
  let c := PBound.const (s := s)
  exact (n *ᵖ n +ᵖ c 1) *ᵖ c 6 +ᵖ (m +ᵖ c 1) *ᵖ ((n *ᵖ n +ᵖ c 1) *ᵖ c 85 +ᵖ c 3) +ᵖ c 1

theorem poly_tutte (n : PBound s N) (m : PBound s M) (w : PBound s X) :
    PBound s (fun x => tutteCost (N x) (M x) (X x)) := by
  let c := PBound.const (s := s)
  exact c 2 +ᵖ poly_input n m +ᵖ c 1 +ᵖ c 2 +ᵖ c 1 +ᵖ poly_evalCost n n m (c 0) w +ᵖ c 1

theorem poly_diff (m : PBound s M) (b : PBound s B) (h : PBound s H) :
    PBound s (fun x => diffCost (M x) (B x) (H x)) := by
  let c := PBound.const (s := s)
  have d := c 6 +ᵖ (m +ᵖ c 1) *ᵖ c 23 +ᵖ c 1
  exact (c 2 +ᵖ b +ᵖ c 1) +ᵖ (c 3 +ᵖ d +ᵖ c 1 +ᵖ b +ᵖ c 1) +ᵖ h +ᵖ h +ᵖ c 1

theorem poly_sum (m : PBound s M) (b : PBound s B) (h : PBound s H) :
    PBound s (fun x => sumCost (M x) (B x) (H x)) :=
  (m +ᵖ .const 1) *ᵖ (b +ᵖ .const 1 +ᵖ h +ᵖ .const 3)

theorem poly_pick (w : ℕ) (m : PBound s M) (b : PBound s B) :
    PBound s (fun x => pickCost (M x) w (B x)) :=
  (m +ᵖ .const 1) *ᵖ (b +ᵖ .const 5 +ᵖ .const w +ᵖ .const 2)

theorem poly_columns (m : PBound s M) (b : PBound s B) :
    PBound s (fun x => columnsCost (M x) (B x)) :=
  (m +ᵖ .const 2 +ᵖ .const 1) *ᵖ (b +ᵖ .const 3 +ᵖ .const 2)

theorem poly_test (n : PBound s N) (m : PBound s M) (w : PBound s X) :
    PBound s (fun x => testCost (N x) (M x) (X x)) := by
  let c := PBound.const (s := s)
  have e := poly_evalHeight m (c 0) w
  have d := poly_tutte n m w +ᵖ PIT.Det.poly_detCost n e +ᵖ c 1
  have dh := (n +ᵖ c 1).pow 3 *ᵖ (e +ᵖ c 1)
  have one := c 10 +ᵖ poly_diff m d dh +ᵖ c 1
  have oh := dh +ᵖ dh +ᵖ c 1
  have two := poly_diff m one oh
  have th := oh +ᵖ oh +ᵖ c 1
  have edge := poly_sum m (c 9 +ᵖ (c 11 +ᵖ one +ᵖ c 1) +ᵖ c 2) oh
  have inner := poly_sum m (c 100 +ᵖ (c 17 +ᵖ two +ᵖ c 1) +ᵖ c 2) th
  have ih := m *ᵖ (th +ᵖ c 1)
  have cross := poly_sum m inner ih
  have ch := m *ᵖ (ih +ᵖ c 1)
  have eh := m *ᵖ (oh +ᵖ c 1)
  have sign := c 6 +ᵖ (c 6 +ᵖ d +ᵖ c 1) +ᵖ c 2
  have l := c 5 +ᵖ cross +ᵖ c 2
  have r := sign +ᵖ edge +ᵖ dh +ᵖ eh +ᵖ c 1
  have rh := dh +ᵖ eh +ᵖ c 1
  have a := l +ᵖ r +ᵖ ch +ᵖ rh +ᵖ c 1
  exact a +ᵖ (ch +ᵖ rh +ᵖ c 1) +ᵖ c 4

theorem poly_isolate (n : PBound s N) (m : PBound s M) (w : PBound s X) :
    PBound s (fun x => isolateCost (N x) (M x) (X x)) := by
  let c := PBound.const (s := s)
  have nz := c 7 +ᵖ w +ᵖ c 4
  have conf := poly_pick 3 (m *ᵖ m) (c 207 +ᵖ (nz +ᵖ nz +ᵖ c 2) +ᵖ c 2)
  have d := c 7 +ᵖ (m +ᵖ c 1) *ᵖ c 23 +ᵖ c 1
  have b := c 3 +ᵖ d +ᵖ c 1 +ᵖ poly_test n m w +ᵖ c 1
  have cut := b +ᵖ d +ᵖ (c 12 +ᵖ (m +ᵖ c 1) *ᵖ c 224 +ᵖ c 1) +ᵖ c 1
  have shrink := c 6 +ᵖ conf +ᵖ c 1 +ᵖ c 2 +ᵖ cut +ᵖ c 1
  have loop := c 2 +ᵖ (m +ᵖ c 1) *ᵖ (c 6 +ᵖ shrink +ᵖ c 1 +ᵖ c 2)
  exact loop +ᵖ (m +ᵖ c 1) *ᵖ (c 5 +ᵖ w +ᵖ c 7) +ᵖ c 1

theorem poly_reduce (L : ℕ) (n : PBound s N) (m : PBound s M) (g : PBound s G)
    (h : PBound s H) (w : PBound s X) :
    PBound s (fun x => reduceCost L (N x) (M x) (G x) (H x) (X x)) := by
  let c := PBound.const (s := s)
  have k := w +ᵖ h +ᵖ c 1
  have a := WS.pbound_pointAddCost m w h
  have probe := c 9 +ᵖ (c 7 +ᵖ a +ᵖ c 1) +ᵖ c 1 +ᵖ poly_test n m k +ᵖ c 1
  have find := WS.pbound_findCost L m g (c 4) probe
  have fail := poly_columns m (c 10 +ᵖ find +ᵖ c 1 +ᵖ c 1 +ᵖ c 7 +ᵖ c 1)
  have one := c 2 +ᵖ poly_columns m (c 25) +ᵖ c 3 +ᵖ c 1
  have elim := poly_columns m
    (c 17 +ᵖ poly_test n m (c 0) +ᵖ c 1 +ᵖ c 12 +ᵖ c 1 +ᵖ one +ᵖ c 1)
  have r := c 13 +ᵖ (c 8 +ᵖ a +ᵖ c 1) +ᵖ c 1 +ᵖ poly_isolate n m k +ᵖ c 1
  have step := c 13 +ᵖ r +ᵖ c 1 +ᵖ c 3 +ᵖ c 1 +ᵖ elim +ᵖ c 1
  have pass := fail +ᵖ c 2 +ᵖ step +ᵖ c 1
  exact poly_columns m (poly_columns m (c 9)) +ᵖ
    (m +ᵖ c 2 +ᵖ c 1) *ᵖ (pass +ᵖ c 2)

theorem poly_base (t : Plan) (n : PBound s N) (m : PBound s M) (g : PBound s G)
    (h : PBound s H) : PBound s (fun x => baseCost t (N x) (M x) (G x) (H x)) := by
  let c := PBound.const (s := s)
  have st := poly_stackCost (c 2) n n m (c 0)
  have prep := c 1 +ᵖ (c 3 +ᵖ st +ᵖ c 1) +ᵖ c 1
  have w := PIT.poly_reach t.base n m h
  have phase := poly_phaseCost t.base t.first n n m g (c 0) h w
  have loop := WS.pbound_zeroCost m +ᵖ (n +ᵖ c 1) *ᵖ (phase +ᵖ c 2)
  have r := prep +ᵖ loop +ᵖ c 1
  exact c 2 +ᵖ poly_input n m +ᵖ c 1 +ᵖ c 2 +ᵖ c 1 +ᵖ r +ᵖ c 1

theorem poly_center (t : Plan) (n : PBound s N) (m : PBound s M) (g : PBound s G)
    (h : PBound s H) : PBound s (fun x => centerCost t (N x) (M x) (G x) (H x)) := by
  let c := PBound.const (s := s)
  have w := PIT.poly_reach t.base n m h
  have b := (n *ᵖ (m *ᵖ c 2) +ᵖ c 1) *ᵖ c 67 +ᵖ
    (m *ᵖ c 2 *ᵖ n +ᵖ c 1) *ᵖ c 67 +ᵖ c 1
  have e := poly_evalHeight m (c 0) w
  have p := poly_projectCost (c 2) n n m (c 0) e
  have arr := c 2 +ᵖ b +ᵖ c 1 +ᵖ poly_tutte n m w +ᵖ c 1 +ᵖ p +ᵖ c 1 +ᵖ c 1
  have sat := WS.pbound_saturateCost t.system t.last m g (poly_coreHeight n n (c 0) e) h
  have z := c 6 +ᵖ arr +ᵖ c 1 +ᵖ c 3 +ᵖ c 1 +ᵖ sat +ᵖ c 1
  have sh := WS.pbound_count t.system m *ᵖ (h +ᵖ c 1)
  have step := c 2 +ᵖ z +ᵖ c 1 +ᵖ WS.pbound_pointAddCost m w sh +ᵖ c 1
  exact c 1 +ᵖ poly_base t n m g h +ᵖ c 1 +ᵖ step +ᵖ c 1

theorem poly_answer (t : Plan) (n : PBound s N) (m : PBound s M) (g : PBound s G)
    (h : PBound s H) : PBound s (fun x => answerCost t (N x) (M x) (G x) (H x)) := by
  let c := PBound.const (s := s)
  have sh := WS.pbound_count t.system m *ᵖ (h +ᵖ c 1)
  have x := PIT.poly_reach t.base n m h +ᵖ sh +ᵖ c 1
  have start := c 1 +ᵖ poly_center t n m g h +ᵖ c 1
  have system := start +ᵖ poly_reduce t.last n m g h x +ᵖ c 1
  have out := poly_pick 3 (m +ᵖ c 2) (c 7) +ᵖ c 1 +ᵖ
    (c 5 +ᵖ (m +ᵖ c 1) *ᵖ c 10 +ᵖ c 1 +ᵖ c 1) +ᵖ c 1
  have list := poly_pick 3 (m *ᵖ m) (c 100) +ᵖ c 3
  exact c 2 +ᵖ list +ᵖ c 1 +ᵖ (system +ᵖ out +ᵖ c 1) +ᵖ c 2

end Pfaffian.Cost
