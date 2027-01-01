import FastLDMI.Maintain.Unit

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Prune
open Arbor Polar Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {H : Finset V} {C : V → Prop} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {g : V → K}

/-- Remove coefficients strictly above the root price at the top.
The endpoint equality is retained. A replacement row is stored only
once, with unrelated components sharing that row. -/
def old (x : Store V K) (i : V) := match x.nodes (x.m i) with
  | .fork _ f _ _ => f i
  | _ => 0

def row (x : Store V K) (i : V) := if x.q i ≤ x.q (x.m i) then old x i else 0

def entry (H : Finset V) (x : Store V K) (i : V) :=
  if x.m i ∈ H then
    match x.nodes (x.m i) with
    | .fork _ f _ _ =>
      if x.m i = i then 1 else if x.q (x.m i) < x.q i then -f i else 0
    | _ => 0
  else 0

def shear (H : Finset V) (x : Store V K) : Decision V K :=
  ⟨x.m,fun _ => .off,entry H x⟩

def record (H : Finset V) (x : Store V K) (i : V) : Twig V K :=
  if i ∈ H then
    match x.nodes i with
    | .fork l _ b a => .fork l (row x) b a
    | y => y
  else x.nodes i

def trim (H : Finset V) (x : Store V K) : Store V K :=
  ⟨⟨x.m,x.q,(shear H x).transformed x.B⟩,record H x⟩

theorem formula (v : x.nodes h = .fork l f b a) (u : x.m i = h) :
    row x i = if x.q i ≤ x.q h then f i else 0 := by
  simp only [row,old,u,v]

theorem column (v : x.nodes h = .fork l f b a) (m : h ∈ H) (u : x.m i = h) :
    (shear H x).row i = if h = i then 1 else if x.q h < x.q i then -f i else 0 := by
  simp only [shear,entry,u,v,if_pos m]

theorem join (v : x.nodes h = .fork l f b a) (m : h ∈ H) (u : x.m i = h) :
    row x i = combine h f (shear H x).row i := by
  rw [formula v u,combine,Pi.add_apply,Pi.sub_apply,Star.delta,column v m u]
  by_cases z : h = i
  · subst i; simp
  rw [if_neg z,if_neg z]; split_ifs <;> first | omega | simp

theorem order (x : Store V K) (H : Finset V) {i}
    (w : (shear H x).row i ≠ 0) : x.q (x.m i) ≤ x.q i := by
  simp only [shear,entry] at w
  split at w
  · split at w <;> try contradiction
    split_ifs at w
    · rw [show x.m i = i by assumption]
    · omega
    · contradiction
  · contradiction

theorem allowed (H : Finset V) (x : Store V K) : Respects x.q x.q (shear H x).back := by
  intro i j n
  by_cases z : i = j
  · rw [z]
  have b : (shear H x).mix i j ≠ 0 := by
    simpa [Decision.back,Matrix.one_apply,z] using n
  simp only [Decision.mix,Decision.rate,of_apply] at b
  split_ifs at b <;> try contradiction
  rw [← show (shear H x).group j = i by assumption]
  exact order x H b

theorem capped (k : x.m h = h) (v : x.nodes h = .fork l f b a)
    (u : Branch P (fun i => x.m i = h) h x.q L l f b M)
    (j : V) (r : x.m j = h) (w : row x j ≠ 0) : b.q j ≤ b.q h + 2*l := by
  by_cases e : j = h
  · subst j; have := u.positive; omega
  have y : x.q j ≤ x.q h := by by_contra t; exact w ((formula v r).trans (if_neg t))
  rw [u.prices _ r,u.prices _ k,if_pos rfl,if_neg e] at y; omega


end
end FastLDMI.Prune
