import NR53.RefTime

/-! Two explicit point comparisons and up to two writes per post give a linear construction cost. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
section
open Front
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {x : I → X} {p : Pane F} {c₀ : Config F} {C : I → Config F}
  {G₀ : I → Pane F}

theorem fixed_earlyPut {a : X → Mem ℕ} {j t : X → ℕ}
    (b : Fixed F a) (c : Fixed F j) (d : Fixed F t) :
    Fixed F (fun x => earlyPut (a x) (j x) (t x)) :=
  Fixed.by_test (d.lt (b.get c)) (b.put c d) b

theorem paid_references (c : Paid F x C T) (p : Paid F x G₀ T) (h : Budget T)
    (e : ∀ i, ((C i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => references (C i) (G₀ i) (C i).2.2.1) T := by
  apply (c.pair p).seq
  let Y := Config F × Pane F
  have a := (Fixed.var (F:=F) (X:=Y)).fst.snd.snd.fst
  have u := Fixed.var (F:=F) (X:=(Y × ℕ) × Mem ℕ)
  have l := u.fst.fst.snd.snd.fst.get u.fst.snd
  have r := u.fst.fst.snd.snd.snd.get u.fst.snd
  have b := fixed_earlyPut u.snd u.fst.snd r
  have y := l.fst.branch (Fixed.by_test l.snd.snd.isZero b
    (fixed_earlyPut b l.snd.fst r)) u.snd
  exact a.payScan (a.inc (.num 2)).empty y _ h e

end

/-! Obtain normalized ranks and retain the insertion mask and raw positions for later parent translation. -/
section
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}
variable {c₂ : X → Config F} {r₂ s₂ : X → Mem ℕ} {A₁ A₂ : I → Mem ℕ}
variable {v₂ v₃ : X → Pin} {h₂ : X → Inbox} {e₂ : X → Reserve.Event}
  {H₁ H₂ : I → Inbox} {E₁ : I → Reserve.Event} {S₃ : I → Pin}
variable {J₁ J₂ : I → Shelf} {B₁ : I → Bool} {v₄ : X → Shelf} {l₂ : X → ℕ}
variable {Y₁ Y₂ : I → Sides} {v₅ : X → Sides} {b₂ : X → Bool}
variable {V₁ V₂ : I → Foyer F} {f₃ : X → Foyer F}
variable {M₁ M₂ : I → Mem Bool} {Z₁ Z₂ : I → Mem ℕ}
variable {Sₐ : I → Shifts F} {sₐ : X → Shifts F}
variable {Cₐ : I → Rulebook F} {G₁ G₂ : I → Cursor F} {g₁ : X → Cursor F}
  {b₃ : X → Rulebook F}

def rankBase (n : ℕ) := 2*(n+2)

def position (c : Config F) (p : Pane F) (s : Mem ℕ) (a : Mem Bool) (i : ℕ) :=
  let n := c.2.2.1
  if oldAt c.1 i then
    if a i then 2*((n+1)*s i+i)
    else 2*((n+1)*p.2.2 i+n)
  else 2*i+1

def positions (c : Config F) (p : Pane F) (a : Mem Bool) :=
  tab 0 c.2.2.1 (position c p (references c p c.2.2.1) a)

abbrev RankMap := Mem Bool × Mem ℕ × Windows.Order

def rankMap (c : Config F) (p : Pane F) : RankMap :=
  let n := c.2.2.1
  let a := otherUsed p n
  let b := positions c p a
  (a,b,ordinal n (rankBase n) b)

theorem fixed_position (c : Fixed F c₂) (p : Fixed F p₁) (s : Fixed F s₂)
    (a : Fixed F b₁) (j : Fixed F i₁) :
    Fixed F (fun x => position (c₂ x) (p₁ x) (s₂ x) (b₁ x) (i₁ x)) := by
  have n := c.snd.snd.fst
  have e := n.inc (.num 1)
  have two := Fixed.num (F:=F) (X:=X) 2
  have y := two.times ((e.times (s.get j)).inc j)
  have b := two.times ((e.times (p.snd.snd.get j)).inc n)
  exact (fixed_oldAt c.fst j).branch ((a.get j).branch y b) ((two.times j).inc (.num 1))

variable {G₀ : I → Pane F}

theorem paid_positions (c : Paid F x C T) (p : Paid F x G₀ T) (a : Paid F x M₁ T)
    (h : Budget T) (e : ∀ i, ((C i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => positions (C i) (G₀ i) (M₁ i)) T := by
  apply (c.pair (p.pair ((paid_references c p h e).pair a))).seq
  have r := Fixed.left (F:=F) (X:=Config F × Pane F × Mem ℕ × Mem Bool) (Y:=ℕ)
  exact Fixed.left.snd.snd.fst.payTab (.num 0)
    (fixed_position r.fst r.snd.fst r.snd.snd.fst r.snd.snd.snd Fixed.right) _ h e

theorem paid_rankMap (c : Paid F x C T) (p : Paid F x G₀ T)
    (h : Budget T) (e : ∀ i, ((C i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => rankMap (C i) (G₀ i)) T := by
  have n := c.snd.snd.fst
  have a := paid_otherUsed n p h e
  have b := paid_positions c p a h e
  have k := n.thenFixed ((Fixed.num 2).times (Fixed.var.inc (.num 2))) h
  let q := fun i => (7:ℝ)*T i
  have g (i) : T i ≤ q i := by unfold q; linarith [h i]
  have r : Budget q := fun i => (h i).trans (g i)
  have m := paid_ordinal (n.mono g) (k.mono g) (b.mono g) r (fun i => (e i).trans (g i))
    (fun i => by dsimp only [q]; push_cast; linarith [h i,e i])
  exact a.pair (b.pair (m.grow 7 (fun i => by simp [q])))

end

end NR53.Reserve
