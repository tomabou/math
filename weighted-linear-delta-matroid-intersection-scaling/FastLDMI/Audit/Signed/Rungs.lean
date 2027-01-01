import FastLDMI.Audit.Signed.Clock

/-!
# Indices converted into signed grades

A visible slot and its private mate have the same role. For both
directions, the paid lookup gives an index bounded by the local clock.
Thus even the temporary values in `Print.tariff`, including `k+1`,
stay within the indicated range.
-/

open LDMI Finset
namespace FastLDMI.Audit.Signed
open HI HI.Frozen Blocking Blocking.Regions

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {F : Frozen T I R K} {d : ℕ} {M : Mat (Axes T I) K}
    {P : Finset (Finset (V T I R))} {H : Finset (V T I R)}
    {h : ℤ} {u : Family T I R K}
    {U : Type} [DecidableEq U] [Fintype U] {B : Stock T I R K}
    {q : Regions.Layout T I R K U} {i : U} {b : Bool} {c : V T I R} {k : ℕ}

def Sized (D p : ℤ) (k : ℕ) : Prop :=
  0 ≤ p ∧ 0 ≤ (k:ℤ)+1 ∧ 2*((k:ℤ)+1) ≤ D ∧ p+2*((k:ℤ)+1) ≤ D

def Fits (D : ℤ) (f : V T I R → ℤ) (p : Card T I R K) :=
  match p.2 with
  | .source => True
  | .step k | .out k _ => Sized D (f p.1) k

theorem sized (r : Indexed F d P H B q) (f : Focus M F d P H)
    (t : Truth M F d P u) (a : Ready F d P u B) (p : Bottom F d H h)
    (m : c ∈ blocks F P H) (j : k < width d B c) :
    Sized (2*F.atCut d H) (base F d c) k := by
  have g := r.blueprint f t a p c
  have s : (rungs F d P H B q).Stage c k := ⟨m,j⟩
  obtain ⟨lo,hi⟩ := g.range s
  change base F d c + 2*(width d B c:ℤ) ≤ 2*F.atCut d H - h at hi
  have w := bottom f p
  unfold Sized
  omega

theorem fits (r : Indexed F d P H B q) (f : Focus M F d P H)
    (t : Truth M F d P u) (a : Ready F d P u B) (p : Bottom F d H h)
    {v : Card T I R K} (e : q.read i = some (v,b)) :
    Fits (2*F.atCut d H) (base F d) v := by
  obtain ⟨c,y⟩ := v
  have z : ∃ j, q.defined c y j := by
    cases b
    · exact ⟨_,e⟩
    exact ⟨_,r.flip e⟩
  obtain ⟨j,z⟩ := z
  cases y with
  | source => trivial
  | step i =>
    obtain ⟨m,k,_⟩ := r.entrance.mp z
    exact sized r f t a p m k
  | out i token =>
    obtain ⟨m,k,_⟩ := r.exit z
    exact sized r f t a p m k

end FastLDMI.Audit.Signed
