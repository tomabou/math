import FastLDMI.Blocking.LocalTable

/-! A complete local instance. Only masks, scalar tables and packet
arrays are operational inputs. The shell forest and reference
directions occur solely in the specification theorem. -/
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


def package (r : List (Card T I R K)) (s : LocalTable T I R K r.length) :
    MM.Result (Σ m, LocalTable T I R K m) :=
  let n := Seq.count r
  have h : n.value = r.length := by rw [show n = _ from Seq.count_eq r]
  ⟨⟨n.value,h.symm ▸ s⟩,1+n.cost+2⟩

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] [Field K] [DecidableEq K]
    [Fintype T] [Fintype I] [Fintype R] in
theorem package_eq (r : List (Card T I R K)) (s : LocalTable T I R K r.length) :
    package r s = ⟨⟨r.length,s⟩,1+(3+5*r.length)+2⟩ := by
  simp [package,Seq.count_eq]

def collectTable (Z : List (Card T I R K)) (t : MM.Result (LocalTable T I R K Z.length)) :=
  let r := package Z t.value
  (⟨r.value,10+t.cost+2+r.cost⟩ : MM.Result (Σ m, LocalTable T I R K m))

def assemble (axis : Axis (V T I R)) (e : V T I R ≃ Fin w) (bb : List (V T I R))
    (A : Mat (V T I R) K) (D h : ℤ) (f : V T I R → ℤ) (x : V T I R)
    (C : Finset (V T I R)) (n : V T I R → ℕ) (Z : List (Card T I R K)) :=
  collectTable Z (draw axis e Z bb A D h f x C n)

def build (axis : Axis (V T I R)) (e : V T I R ≃ Fin w) (ss bb : List (V T I R))
    (A : Mat (V T I R) K) (D h : ℤ) (f : V T I R → ℤ) (x : V T I R)
    (C : Finset (V T I R)) (n : V T I R → ℕ) (L : V T I R → Packet T I R K) :=
  let z := issue K axis ss bb n L
  let r := assemble axis e bb A D h f x C n z.value
  (⟨r.value,4+z.cost+r.cost⟩ : MM.Result (Σ m, LocalTable T I R K m))

abbrev newInstance (axis : Axis (V T I R)) (e : V T I R ≃ Fin w) (ss bb : List (V T I R))
    (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) (B : Stock T I R K) (h : ℤ) (x : V T I R) :=
  build axis e ss bb F.A (2*F.atCut d H) h (base F d) x (blocks F P H)
    (width d B) (packets d B)

private theorem shell_charge {a b c s k i r : ℕ}
    (u : (1+a)*(1+b) ≤ 10*s) (v : c ≤ 18*s) (q : 64 ≤ k)
    (w : i ≤ 150*(1+b+a)) (z : r ≤ 2200*((1+a)*(1+b)+c)*k) :
    4+i+(10+r+2+(1+(3+5*a)+2)) ≤ 62000*s*k := by
  have p : 1+b+a ≤ (1+a)*(1+b) := by nlinarith
  have x : r ≤ 2200*(28*s)*k := z.trans (by gcongr; omega)
  have := Nat.mul_le_mul_left s q
  simp only [mul_assoc] at x ⊢
  omega

omit [DecidableEq K] in
theorem Listed.paid (l : Listed F P H ss bb) (f : Focus M F d P H) (t : Truth M F d P u)
    (r : Ready F d P u B)
    (out : Deck.Addr (Chart d B ss bb).length → Option (Deck.Addr (Chart d B ss bb).length)) :
    (Deck.touches (Chart d B ss bb) bb out).length ≤ 18*spent P H (dais H univ).card := by
  apply (l.pairs_le f t r out).trans
  rw [spent,← l.sourceSet,List.toFinset_card_of_nodup l.uniqueS]
  nlinarith

set_option maxRecDepth 4000 in
theorem prepare (l : Listed F P H ss bb) (f : Focus M F d P H)
    (t : Truth M F d P u) (r : Ready F d P u B) (h : ℤ) (x : V T I R)
    (axis : Axis (V T I R)) (e : V T I R ≃ Fin w) :
    let v := newInstance axis e ss bb F d P H B h x
    (∃ q, Filled F d P H B h x q v.value.2) ∧
    v.cost ≤ 62000*spent P H (dais H univ).card*fee v.value.1 w := by
  obtain ⟨z,k⟩ := issue_spec K axis ss bb (width d B) (packets d B)
  have i := l.indexed t r
  obtain ⟨a,b,c,j,s⟩ := raw_spec i l axis e h x
  have le := l.paid f t r (outlet F d P H B (Deck.supply (Chart d B ss bb)))
  change (issue K axis ss bb (width d B) (packets d B)).value = Chart d B ss bb at z
  let Z := Chart d B ss bb
  let W := drawInput axis e Z bb F d P H B h x
  have eq : newInstance axis e ss bb F d P H B h x =
      ⟨⟨Z.length,W.value⟩,4+(issue K axis ss bb (width d B) (packets d B)).cost+
        (10+W.cost+2+(1+(3+5*Z.length)+2))⟩ := by
    dsimp only [newInstance,build]
    rw [z]
    dsimp only [assemble,collectTable]
    rw [package_eq]
  dsimp only
  rw [eq]
  exact ⟨⟨Deck.supply (Chart d B ss bb),i,a,b,c,l.bounded f t r,j.trans le⟩,
    shell_charge (l.budget f t r) le (fee_ge _ _) k s⟩
end
end FastLDMI.Blocking.Regions
