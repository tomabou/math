import FastLDMI.Blocking.TableRun
import FastLDMI.Blocking.TouchesRun
import FastLDMI.Blocking.Typeset

/-! Allocate and fill a complete local instance starting with an
enumerated chart. Only scalar arrays are passed to the sparse sweep. -/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [DecidableEq K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}

open Layers

variable {U : Type} [DecidableEq U] [Fintype U] {B : Stock T I R K}
  {q : Layout T I R K U} {i' j' : U} {k : ℕ} {c : V T I R} {h : ℤ}

open Emit Emit.Dir
variable {ss bb : List (V T I R)} {m w : ℕ} {a₀ : Axis (V T I R)}
    {e : V T I R ≃ Fin w}


structure LocalTable (T I R K : Type) (m : ℕ) where
  info : Detail T I R K m
  matrix : Mat (Deck.Addr m) K
  rows : Forest.Cols (m+m+1)

def draw (axis : Axis (V T I R)) (e : V T I R ≃ Fin w)
    (Z : List (Card T I R K)) (bb : List (V T I R))
    (A : Mat (V T I R) K) (D h : ℤ) (f : V T I R → ℤ) (x : V T I R)
    (C : Finset (V T I R)) (n : V T I R → ℕ) : MM.Result (LocalTable T I R K Z.length) :=
  let l := Dir.image K e Z
  let v := Print.typeset e l.value D h f x C n
  let p := Lines.sample Z bb v.value.out
  let s := (A,D,v.value.out,v.value.price,v.value.label,v.value.words)
  let t := scatter axis s p.value
  ⟨⟨v.value,t.value.1,t.value.2⟩,
    2+l.cost+8+v.cost+1+3+p.cost+4+10+2+t.cost+2+3⟩

abbrev presentData (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) (B : Stock T I R K)
    (q : Layout T I R K (Deck.Addr m)) (h : ℤ) (x : V T I R) :=
  detail q (2*F.atCut d H) h (base F d) x (blocks F P H) (width d B)

abbrev drawInput (axis : Axis (V T I R)) (e : V T I R ≃ Fin w)
    (Z : List (Card T I R K)) (bb : List (V T I R)) (F : Frozen T I R K)
    (d : ℕ) (P : Finset (Finset (V T I R))) (H : Finset (V T I R))
    (B : Stock T I R K) (h : ℤ) (x : V T I R) :=
  draw axis e Z bb F.A (2*F.atCut d H) h (base F d) x (blocks F P H) (width d B)

def fee (m w : ℕ) := priceAt m w + Sparse.Step.fee (m+m+1)

theorem fee_ge (m w : ℕ) : 64 ≤ fee m w :=
  le_trans (price_pos m w) (Nat.le_add_right _ _)

def spent (P : Finset (Finset (V T I R))) (H : Finset (V T I R)) (k : ℕ) :=
  (H.card+1)*(1+k)+(increase P H).card

structure Filled (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) (B : Stock T I R K) (h : ℤ) (x : V T I R)
    (q : Layout T I R K (Deck.Addr m)) (s : LocalTable T I R K m) : Prop where
  indexed : Indexed F d P H B q
  contents : s.info = presentData F d P H B q h x
  entries : s.matrix = matrix F d P H B q h x
  rows : Forest.Listed s.matrix s.rows
  height : m ≤ 4*H.card
  mass : Forest.mass s.rows ≤ 18*spent P H (dais H univ).card

omit [DecidableEq K] in
theorem Listed.budget (a : Listed F P H ss bb) (f : Focus M F d P H)
    (t : Truth M F d P u) (r : Ready F d P u B) :
    (1+(Chart d B ss bb).length)*(1+bb.length) ≤ 10*spent P H (dais H univ).card := by
  have k := a.bounded f t r
  have e := f.span
  rw [← a.blockSet,List.toFinset_card_of_nodup a.uniqueB] at e
  have l := a.length.2
  unfold spent
  nlinarith

set_option maxRecDepth 5000 in
omit [Fintype R] in
theorem raw_spec {Z : List (Card T I R K)} (i : Indexed F d P H B (Deck.supply Z))
    (l : Listed F P H ss bb) (ax : Axis (V T I R)) (e : V T I R ≃ Fin w)
    (h : ℤ) (x : V T I R) :
    let v := drawInput ax e Z bb F d P H B h x
    let q := Deck.supply Z
    let p := Deck.touches Z bb (outlet F d P H B q)
    v.value.info = presentData F d P H B q h x ∧
    v.value.matrix = matrix F d P H B q h x ∧
    Forest.Listed v.value.matrix v.value.rows ∧
    Forest.mass v.value.rows ≤ p.length ∧
    v.cost ≤ 2200*((1+Z.length)*(1+bb.length)+p.length)*fee Z.length w := by
  let D := 2*F.atCut d H
  let q := Deck.supply Z
  let out := outlet F d P H B q
  let data := presentData F d P H B q h x
  let S : Sheet (V T I R) K (Z.length+Z.length+1) :=
    (F.A,D,out,data.price,data.label,data.words)
  let p := Deck.touches Z bb out
  obtain ⟨u,a⟩ := Dir.image_spec K e Z
  obtain ⟨y,b⟩ := Print.typeset_spec e (Dir.state Z) D h (base F d) x
    (blocks F P H) (width d B) (directory_fit Z)
  obtain ⟨z,c⟩ := Lines.sample_spec Z bb out
  obtain ⟨j,m,k,r⟩ := scatter_spec ax S p
    (hit_pair i (fun v w => (l.block v).mpr w) h x)
  rw [← j] at m
  change (Print.typeset e (Dir.state Z) (2*F.atCut d H) h (base F d) x
    (blocks F P H) (width d B)).value = data at y
  simp only [drawInput,draw,u,y,show data.out = out from rfl,z]
  refine ⟨by trivial,j,m,k,?_⟩
  have p₀ := price_pos Z.length w
  have z₀ := Sparse.fee_ge (Z.length+Z.length+1)
  have bp : 1+Z.length ≤ (1+Z.length)*(1+bb.length) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have t : 1 ≤ (1+Z.length)*(1+bb.length) := by omega
  change (Lines.sample Z bb out).cost ≤ 300*((1+Z.length)*(1+bb.length)+p.length) at c
  change 2+_+8+(Print.typeset e _ D _ _ _ _ _).cost+1+3+(Lines.sample Z bb out).cost+
    4+10+2+(scatter ax S p).cost+2+3 ≤ 2200*((1+Z.length)*(1+bb.length)+p.length)*_
  unfold fee
  nlinarith
end
end FastLDMI.Blocking.Regions
