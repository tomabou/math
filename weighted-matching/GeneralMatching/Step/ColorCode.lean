import GeneralMatching.Step.Color

/-! 価格とスラックの表を計算する費用。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def linkMoney : Code ℝ (fun x : ℝ × ℝ => toLex x) := arg
theorem linkMoney_time (x : ℝ × ℝ) : linkMoney.time x = 1 := rfl

def colored : Code ℝ (fun x : (ℕ × Bits × Reals × Reals) × Named =>
    GM.colored x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) :=
  let mark := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.fst)).seq markedAt
  let test := (arg.snd.seq fork).binary (mark.unary .negB) .andB
  let a := (arg.fst.fst.pair (arg.fst.snd.snd.fst.pair arg.snd.fst)).seq Trie.P.price
  let b := (arg.fst.fst.pair (arg.fst.snd.snd.snd.pair arg.snd.fst)).seq Trie.P.price
  arg.snd.fst.pair ((a.pair (branch test b (atom .zero))).seq linkMoney)

def color : Code ℝ (fun x : ℕ × Stage × Reals => GM.color x.1 x.2.1 x.2.2) :=
  let q := arg.snd.fst.snd
  (arg.fst.pair ((arg.fst.pair (q.snd.fst.pair (q.fst.pair arg.snd.snd))).pair
    arg.snd.fst.fst)).seq (build colored)

def externalTest : Code ℝ (fun x : (ℕ × Indices) × GM.Edge =>
    GM.externalTest x.1.1 x.1.2 x.2) :=
  let a := (arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd.fst)).seq locate
  let b := (arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd.snd.fst)).seq locate
  (a.binary b .eqI).unary .negB

def cutEdges : Code ℝ (fun x : (ℕ × Indices) × GM.Edges => GM.cutEdges x.1.1 x.1.2 x.2) :=
  selectRows externalTest

abbrev EdgeInk := ℕ × ℕ × Bits × Reals × Bank

def edgeColor : Code ℝ (fun x : EdgeInk × GM.Edge =>
    GM.edgeColor x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) :=
  let h := arg.fst.snd.snd.snd.snd
  let a := (arg.fst.fst.pair (h.pair arg.snd.snd.fst)).seq coin
  let b := (arg.fst.fst.pair (h.pair arg.snd.snd.snd.fst)).seq coin
  let sum := ((a.pair b).seq addMoney).seq firstMoney
  let g := (arg.fst.fst.pair (arg.fst.snd.snd.fst.pair arg.snd.fst)).seq markedAt
  let i := ((nat 2).binary arg.fst.snd.fst .mulI).binary arg.snd.fst .plusI
  let v := (arg.fst.fst.pair (arg.fst.snd.snd.snd.fst.pair i)).seq Trie.P.price
  arg.snd.fst.pair (((arg.snd.snd.snd.snd.binary sum .minus).pair (branch g (atom .zero) v)).seq linkMoney)

abbrev Ink := ℕ × ℕ × Stage × Access × Reals × GM.Edges

def edgeColors : Code ℝ (fun x : Ink × Bank =>
    GM.edgeColors x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2) :=
  let u := arg.fst.snd.snd.fst
  let p := arg.fst.snd.snd.snd.fst.fst
  let h := (arg.fst.fst.pair (p.pair (u.fst.pair arg.snd))).seq heights
  let w := arg.fst.snd.snd.snd.snd
  let ctx := arg.fst.fst.pair (arg.fst.snd.fst.pair (u.snd.snd.snd.fst.pair (w.fst.pair h)))
  (arg.fst.fst.pair (ctx.pair w.snd)).seq (build edgeColor)

def colors : Code ℝ (fun x : Ink =>
    GM.colors x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :=
  let y := (arg.fst.pair (arg.snd.snd.fst.pair arg.snd.snd.snd.snd.fst)).seq color
  y.pair ((arg.pair y).seq edgeColors)

theorem colored_time (n : ℕ) (m : Bits) (y b : Reals) (i : Named) :
    colored.time ((n,m,y,b),i) ≤ 453*n+250 := by
  have := fork_time i
  have := markedAt_time n m i.1
  have := Trie.P.price_time (W:=ℝ) n y i.1
  have := Trie.P.price_time (W:=ℝ) n b i.1
  unfold colored; scalar_time; simp only [linkMoney_time]; split <;> omega

theorem color_time (n : ℕ) (u : Stage) (b : Reals) :
    color.time (n,u,b) ≤ (684*n+415)*u.1.length+80 := by
  have := build_time colored n (n,u.2.2.1,u.2.1,b) u.1 (453*n+250) (fun _ _ => colored_time ..)
  unfold color; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

theorem externalTest_time (n : ℕ) (p : Indices) (e : GM.Edge) :
    externalTest.time ((n,p),e) ≤ 302*n+170 := by
  have := locate_time n p e.2.1
  have := locate_time n p e.2.2.1
  unfold externalTest; scalar_time; omega

theorem cutEdges_time (n : ℕ) (p : Indices) (w : GM.Edges) :
    cutEdges.time ((n,p),w) ≤ (302*n+232)*w.length+10 :=
  selectRows_time _ _ _ _ (fun _ _ => externalTest_time ..)

theorem edgeColor_time (n V : ℕ) (r : Bits) (b : Reals) (h : Bank) (e : GM.Edge) :
    edgeColor.time ((n,V,r,b,h),e) ≤ 604*n+430 := by
  have := coin_time n h e.2.1
  have := coin_time n h e.2.2.1
  have := addMoney_time (GM.coin n h e.2.1) (GM.coin n h e.2.2.1)
  have := firstMoney_time (GM.coin n h e.2.1+GM.coin n h e.2.2.1)
  have := markedAt_time n r e.1
  have := Trie.P.price_time (W:=ℝ) n b (2*V+e.1)
  unfold edgeColor; scalar_time; simp only [linkMoney_time,nat_time]; split <;> omega

theorem edgeColors_time (n V : ℕ) (u : Stage) (s : Access) (b : Reals) (w : GM.Edges) (y : Bank) :
    edgeColors.time ((n,V,u,s,b,w),y) ≤ (835*n+530)*u.1.length+(835*n+595)*w.length+190 := by
  have := heights_time n s.1 u.1 y
  have := build_time edgeColor n (n,V,u.2.2.2.1,b,GM.heights n s.1 u.1 y) w (604*n+430)
    (fun _ _ => edgeColor_time ..)
  unfold edgeColors; scalar_time; simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

theorem colors_time (n V : ℕ) (u : Stage) (s : Access) (b : Reals) (w : GM.Edges) :
    colors.time (n,V,u,s,b,w) ≤ (2203*n+1360)*u.1.length+(835*n+595)*w.length+420 := by
  have := color_time n u b
  have := edgeColors_time n V u s b w (GM.color n u b)
  unfold colors; scalar_time; simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

end
end GM.P

