import Rank2.Forest.Activation
import Rank2.Forest.PredictionCode

/-! The linear-cost preparation for a batched quadratic nonroot search.
The nonroot program itself is supplied by chapter 1's costed interface. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Activation
open Internal Code Run Fast TwoCode PredictionCode Polynomial

variable {K : Type} [Field K] [DecidableEq K] {A : Wire} {m d w u W U r h : ℕ}
    {x : A K} {g : Gauge K}

def quadP (a b c : Code A Scalar) (k : Fin 3) : Code A Scalar :=
  if k = 0 then a else if k = 1 then b else c

theorem quad_gives {p q s : Code A Scalar} {a b c : K}
    (hp : Gives g p x a w u) (hq : Gives g q x b w u) (hs : Gives g s x c w u)
    (k : Fin 3) : Gives g (quadP p q s k) x (quad a b c k) w u := by
  unfold quadP quad
  split_ifs <;> assumption

def coeffP (p q : VecP A) (D : MatP A) (a b : VecP A) :=
  quadP (dir p D a) (.add (dir q D a) (dir p D b)) (dir q D b)

theorem coeff_gives {p q a b : VecP A} {D : MatP A} {P Q U V' : Vec K} {M : Box2 K}
    (hp : V g p x P w u) (hq : V g q x Q w u) (hD : TwoCode.Mat g D x M w u)
    (ha : V g a x U w u) (hb : V g b x V' w u) (k : Fin 3) :
    Gives g (coeffP p q D a b k) x (coeff P Q M U V' k) (20*w+19) (20*u+45) :=
  quad_gives ((dir_gives hp hD ha).weaken (by omega) (by omega))
    (((dir_gives hq hD ha).add (dir_gives hp hD hb)).weaken (by omega) (by omega))
    ((dir_gives hq hD hb).weaken (by omega) (by omega)) k

def signals (D E : Access A m) (i : Fin m) (j : Fin 4) :=
  if j = 0 then quadP (D.vertex i 0) (E.vertex i 0) (.lit false)
  else if j = 1 then quadP (D.vertex i 1) (E.vertex i 1) (.lit false)
  else if j = 2 then coeffP (D.vertex i) (E.vertex i) (D.up i) (D.ancestor i) (E.ancestor i)
  else coeffP (D.ancestor i) (E.ancestor i) (D.down i) (D.vertex i) (E.vertex i)

variable {C : Mid m K} {b c : Right m K}
    {D E : Access A m} {p : Fin m → Fin m}

theorem signals_give (hb : Ready g D x p C b w u) (hc : Ready g E x p C c w u)
    (i : Fin m) (j : Fin 4) (k : Fin 3) :
    Gives g (signals D E i j k) x (conditions p C b c i j k) (20*w+19) (20*u+45) := by
  unfold signals conditions
  split_ifs
  · exact quad_gives ((hb.vertex i 0).weaken (by omega) (by omega))
      ((hc.vertex i 0).weaken (by omega) (by omega))
      ((Gives.zero g x).weaken (by omega) (by omega)) k
  · exact quad_gives ((hb.vertex i 1).weaken (by omega) (by omega))
      ((hc.vertex i 1).weaken (by omega) (by omega))
      ((Gives.zero g x).weaken (by omega) (by omega)) k
  · exact coeff_gives (hb.vertex i) (hc.vertex i) (hb.up i) (hb.ancestor i) (hc.ancestor i) k
  · exact coeff_gives (hb.ancestor i) (hc.ancestor i) (hb.down i) (hb.vertex i) (hc.vertex i) k

def pack (p : Fin m → Fin m) (C : Mid m K) (b c : Right m K) (i : Fin (m*4)) :=
  conditions p C b c (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def prepare (D E : Access A m) : Code A (Table (Fin (m*4)) (Point 3)) :=
  .tab fun i => .tab (signals D E (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

def prepareWork (m w : ℕ) := m*4*(3*(20*w+21)+2)
def prepareHeight (u : ℕ) := 20*u+45

theorem prepare_meets (hb : Ready g D x p C b w u) (hc : Ready g E x p C c w u) :
    Meets ((prepare D E).run (height g) x) (pack p C b c) (prepareWork m w) (prepareHeight u) := by
  have he := Code.tab_meets fun i : Fin (m*4) =>
    Code.tab_meets fun k => (signals_give hb hc
      (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 k).meets
  simp only [Fintype.card_fin] at he
  exact he

def choose (Z : Code A (Point d)) (D E : Access A m) (q : Avoid d (m*4) 2) :=
  Code.seq (.pair Z (prepare D E)) q

theorem choose_meets {Z : Code A (Point d)} {z : Fin d → K}
    {q : Avoid d (m*4) 2} {P : ℕ[X]}
    (hq : Avoids q r P) (hz : Stage.Alphabet g h z)
    (hZ : Meets (Z.run (height g) x) z W U)
    (hb : Ready g D x p C b w u) (hc : Ready g E x p C c w u) :
    ∃ y : K, Meets ((choose Z D E q).run (height g) x) y
      (W+prepareWork m w+r) (max (max U (prepareHeight u)) (P.eval (h+m*4+prepareHeight u))) ∧
      y ∈ Set.range z ∧ Sweep p C b c y := by
  have hpack (i : Fin (m*4)) (k : Fin 3) : height g (pack p C b c i k) ≤ prepareHeight u :=
    (signals_give hb hc (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 k).small
  obtain ⟨y,hy,hm,he⟩ := hq K g h (prepareHeight u) z (pack p C b c) hz hpack
  refine ⟨y,seq_meets (pair_meets hZ (prepare_meets hb hc)) hy,hm,?_⟩
  intro i j
  simpa only [pack,Equiv.symm_apply_apply] using he (finProdFinEquiv (i,j))

end Rank2.Forest.Activation
