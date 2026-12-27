import GeneralMatching.Step.Goal

/-! 試行ごとの二成分価格。外部辺のスラックの第二成分には辺の乱数だけが残る。 -/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {p : Indices} {a : Bits} {b : Reals} {c r z : ℕ → Money}


def edgeValue (G : Network) (e : ℕ) : GM.Edge := (e,G.a e,G.b e,G.w e)
abbrev Colors := Bank × Bank

def colored (n : ℕ) (f : Bits) (p b : Reals) (d : Named) : ℕ × Money :=
  (d.1,toLex (Trie.price n p d.1,
    if fork d && !markedAt n f d.1 then Trie.price n b d.1 else 0))

def color (n : ℕ) (u : Stage) (b : Reals) :=
  build n u.1 (colored n u.2.2.1 u.2.1 b)

def externalTest (n : ℕ) (top : Indices) (v : GM.Edge) :=
  !decide (locate n top (src v) = locate n top (dst v))

def cutEdges (n : ℕ) (top : Indices) (w : GM.Edges) := w.filter (externalTest n top)

def edgeColor (n V : ℕ) (recorded : Bits) (b : Reals) (h : Bank) (v : GM.Edge) : ℕ × Money :=
  (number v,toLex (wt v - firstPrice (coin n h (src v) + coin n h (dst v)),
    if markedAt n recorded (number v) then 0 else Trie.price n b (2*V+number v)))

def edgeColors (n V : ℕ) (u : Stage) (s : Access) (b : Reals) (w : GM.Edges) (y : Bank) :=
  let h := heights n s.1 u.1 y
  build n w (edgeColor n V u.2.2.2.1 b h)

def colors (n V : ℕ) (u : Stage) (s : Access) (b : Reals) (w : GM.Edges) : Colors :=
  let y := color n u b
  (y,edgeColors n V u s b w y)

structure Painted (n : ℕ) (F : Tree) (G : Network) (c z : ℕ → Money) (v : Colors) : Prop where
  price : RealizesAt n v.1 F.I z
  slack : RealizesAt n v.2 (outsideSet F G) (GM.slack F G.toEnds c z)

variable {s : Access} {V : ℕ} {η : ℕ → ℝ} {h : Bank}

theorem external_ok (d : Design F G K) (top : RealizesAt n p F.I F.top) (he : e ∈ G.E) :
    externalTest n p (edgeValue G e) ↔ External F G.toEnds e := by
  obtain ⟨ha,hb⟩ := d.ends he
  simp [externalTest,edgeValue,src,dst,locate,top.lookup ha,top.lookup hb,External]

theorem cutEdges_ok (d : Design F G K) (top : RealizesAt n p F.I F.top)
    (wok : Catalog G.E (edgeValue G) w) :
    Catalog (outsideSet F G) (edgeValue G) (cutEdges n p w) :=
  wok.mask (outside_sub _ _) (fun _ he => (external_ok d top he).trans
    ((mem_outside.trans (and_iff_right he)).symm))

namespace Current
variable (f : Current n G u F K T N m y t D) (size : Space n Q G)
  (vn : F.I ⊆ range (2*V)) (edges : G.E ⊆ range j)
  (random : RealizesAt n b (range (2*V+j)) η)
include f size vn random

theorem colored_eq (hi : i ∈ F.I) :
    colored n u.2.2.1 u.2.1 b (named K i) = (i,tint (F.branch \ N) y η i) := by
  have rand : i ∈ range (2*V+j) := mem_range.mpr ((mem_range.mp (vn hi)).trans_le
    (Nat.le_add_right ..))
  simp only [colored,named,tint,slice,
    Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,f.price i hi,random.price rand,
    f.fresh _ (size.room f.space _ hi),mem_sdiff]
  have hf := fork_iff f.base.toDesign hi
  simp only [named] at hf
  simp only [hf]

theorem color_ok : RealizesAt n (color n u b) F.I (tint (F.branch \ N) y η) :=
  f.order.list.build (size.room f.space) (fun _ hi => f.colored_eq size vn random hi)

include edges in
omit vn in
theorem edgeColor_eq
    (hh : RealizesAt n h F.I (F.height (tint (F.branch \ N) y η)))
    (he : e ∈ outsideSet F G) :
    edgeColor n V u.2.2.2.1 b h (edgeValue G e) = (e,
      slack F G.toEnds (dyedCost F G T (F.branch \ N) V η) (tint (F.branch \ N) y η) e) := by
  obtain ⟨hm,ho⟩ := mem_outside.mp he
  obtain ⟨ha,hb⟩ := f.base.ends hm
  have hr : 2*V+e ∈ range (2*V+j) := mem_range.mpr (Nat.add_lt_add_left
    (mem_range.mp (edges hm)) _)
  rw [dyed_slack]
  simp only [edgeColor,edgeValue,number,src,dst,wt,hh.coin ha,hh.coin hb,
    f.record _ (size.fit _ hm),random.price hr,slack,extraCost]
  rw [←Tree.outside _ ho,tint_charge]
  rfl

include edges in
theorem paint (a : Tables n F N t s) (wc : Catalog (outsideSet F G) (edgeValue G) w) :
    Painted n F G (dyedCost F G T (F.branch \ N) V η) (tint (F.branch \ N) y η)
      (colors n V u s b w) := by
  have price := f.color_ok size vn random
  have hgt := heights_ok f.order a.parent (size.room f.space) price
  exact ⟨price,wc.build (size.fit.sub (outside_sub ..))
    (fun _ he => f.edgeColor_eq size edges random hgt he)⟩

end Current
end
end GM

