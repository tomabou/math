import FastLDMI.Arms.TF.Band

/-! # Numerical data for the two-source column table -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

def row (v : I → V → K) (g : V → K) (i : I) := g ⬝ᵥ v i

def cols (C : Board I K) (v : I → V → K) (g : V → K) :=
  view (symbols C) (row v g)

def sites (P : List (Band I V K)) := P.map Band.site

structure Screen (B : Matrix V V K) (f : V → K) (v : I → V → K)
    (P : List (Band I V K)) (C : Board I K) : Prop where
  line : ∀ J X L, P = J ++ X :: L → ∀ i ∈ X.full, C.1 i = f ⬝ᵥ v i
  prior : ∀ J X L, P = J ++ X :: L → ∀ i ∈ X.full,
    ∀ Y ∈ J, ∀ j ∈ Y.via, C.2 i j = B Y.site.pivot ⬝ᵥ v i
  sparse : ∀ J X L, P = J ++ X :: L → ∀ i ∈ X.full,
    ∀ j, C.2 i j ≠ 0 → ∃ Y ∈ J, j ∈ Y.via

structure Grid (B : Matrix V V K) (f : V → K) (v : I → V → K)
    (P : List (Band I V K)) (C : Board I K) : Prop extends Screen B f v P C where
  aligned : Aligned P
  all : ∀ i, ∃ X ∈ P, i ∈ X.full

structure Reflect (B : Matrix V V K) (f g : V → K)
    (P : List (Band I V K)) (u : Col I K) (x : V → K) : Prop where
  first : u.f = f ⬝ᵥ x
  second : u.e = g ⬝ᵥ x
  entry : ∀ X ∈ P, ∀ j ∈ X.via, u.r j = B X.site.pivot ⬝ᵥ x

def Bound (P : List (Band I V K)) (a : Finset I) (u : Col I K) :=
  ∀ i ∈ a, u.r i ≠ 0 → ∃ X ∈ P, i ∈ X.via

variable {c e : Col I K}

section
omit [Fintype I] [DecidableEq V]

theorem Screen.front (w : Screen B f v (P ++ L) C) : Screen B f v P C where
  line J X R n := w.line J X (R ++ L) (by rw [n,List.append_assoc,List.cons_append])
  prior J X R n := w.prior J X (R ++ L) (by rw [n,List.append_assoc,List.cons_append])
  sparse J X R n := w.sparse J X (R ++ L) (by rw [n,List.append_assoc,List.cons_append])

omit [LinearOrder I] in
theorem Reflect.sub (p : Reflect B f g P c x) (n : ∀ X ∈ L, X ∈ P) :
    Reflect B f g L c x := ⟨p.first,p.second,fun X m => p.entry _ (n X m)⟩

theorem Screen.reflect (w : Screen B f v (P ++ X :: L) C) (m : i ∈ X.full) :
    Reflect B f g P (cols C v g i) (v i) :=
  ⟨w.line _ _ _ rfl _ m,rfl,w.prior _ _ _ rfl _ m⟩

theorem Screen.bound (w : Screen B f v (P ++ X :: L) C) (m : i ∈ X.full) :
    Bound P a (cols C v g i) :=
  fun _ _ => w.sparse _ _ _ rfl _ m _

theorem Grid.upper (w : Grid B f v P C) (ρ : I → K) :
    Ordered (view (symbols C) ρ) := by
  intro i j m
  obtain ⟨X,y,z⟩ := w.all i
  obtain ⟨J,L,e⟩ := List.append_of_mem y
  by_contra g
  obtain ⟨Y,b,k⟩ := w.sparse _ _ _ e _ z _ g
  have p : Aligned (J ++ X :: L) := e ▸ w.aligned
  exact (p.split.2.2 Y b X (.head _) j (Band.mem k) i z).not_ge m

omit [LinearOrder I] in
theorem Reflect.leave (p : Reflect B f g P c x) (q : Reflect B f g P e y)
    (m : X ∈ P) (n : i ∈ X.via) :
    Reflect B f g P (c.exit e i) (wedge (B X.site.pivot) x y) := by
  refine ⟨?_,?_,fun Y l j k => ?_⟩ <;>
    simp only [Col.exit,Col.blend,wedge,p.entry _ m _ n,q.entry _ m _ n,
      p.first,p.second,q.first,q.second,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      dotProduct_add,dotProduct_smul]
  rw [p.entry _ l _ k,q.entry _ l _ k]

end
end FastLDMI.Arms.TF
