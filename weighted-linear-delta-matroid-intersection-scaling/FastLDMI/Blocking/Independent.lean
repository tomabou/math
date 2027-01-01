import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import FastLDMI.Blocking.Forest

/-!
Online sparse equation selection. Every accepted equation has a test
satisfying the preceding ones and violating that equation. In reverse
arrival order this is a triangular witness for surjectivity. The same
argument after restriction bounds the edge count induced by any
subset of vertices.
-/

namespace FastLDMI.Blocking.Sparse
open Finset
noncomputable section

variable {X E K : Type} [Field K]

abbrev Form (E X K : Type) := E → (X → K) → K

structure Linear (Q : Form E X K) : Prop where
  add : ∀ e x y, Q e (x+y) = Q e x + Q e y
  smul : ∀ e (a : K) x, Q e (a • x) = a * Q e x

def Solves (Q : Form E X K) (L : List E) (z : X → K) :=
  ∀ e ∈ L, Q e z = 0

inductive Free (Q : Form E X K) : List E → Prop where
  | nil : Free Q []
  | cons {L : List E} {e : E} (tail : Free Q L)
      (fresh : ∃ z, Solves Q L z ∧ Q e z ≠ 0) : Free Q (e::L)

structure Choice (Q : Form E X K) (L S : List E) : Prop where
  sub : S.Sublist L
  free : Free Q S
  full : ∀ z, Solves Q S z → Solves Q L z

variable {Q : Form E X K} {L S : List E} {e : E}

theorem Solves.sub {z : X → K} (h : Solves Q L z) (s : S ⊆ L) : Solves Q S z :=
  fun i hi => h i (s hi)

theorem solves_cons {z : X → K} :
    Solves Q (e::L) z ↔ Q e z = 0 ∧ Solves Q L z := List.forall_mem_cons

theorem Free.sub (h : Free Q L) (s : S.Sublist L) : Free Q S := by
  induction s with
  | slnil => exact .nil
  | cons _ _ ih => cases h with | cons t _ => exact ih t
  | cons₂ e k ih =>
    cases h with
    | cons t w =>
      obtain ⟨z,g,p⟩ := w
      exact .cons (ih t) ⟨z,g.sub k.subset,p⟩

theorem Free.nodup (h : Free Q L) : L.Nodup := by
  induction h with
  | nil => simp
  | cons _ w ih =>
    obtain ⟨z,g,p⟩ := w
    exact List.nodup_cons.mpr ⟨fun e => p (g _ e),ih⟩

theorem Free.surjective (h : Free Q L) (l : Linear Q) (b : Fin L.length → K) :
    ∃ z, ∀ i, Q (L.get i) z = b i := by
  induction h with
  | nil => exact ⟨0,fun i => Fin.elim0 i⟩
  | @cons T d _ fresh ih =>
    obtain ⟨w,hw,nz⟩ := fresh
    obtain ⟨u,hu⟩ := ih (fun i => b i.succ)
    refine ⟨u + ((b 0 - Q d u) / Q d w) • w,?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [List.get_cons_zero,l.add,l.smul,div_mul_cancel₀ _ nz,add_sub_cancel]
    | succ j =>
      have hj := hw _ (T.get_mem j)
      change Q (T.get j) _ = _
      rw [l.add,l.smul,hj,mul_zero,add_zero,hu]

def Local (Q : Form E X K) (s : Finset X) (e : E) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → Q e x = Q e y

variable [DecidableEq X]

def extend (s : Finset X) (u : ↥s → K) (i : X) : K := if h : i ∈ s then u ⟨i,h⟩ else 0

def table (l : Linear Q) (s : Finset X) (L : List E) :
    (↥s → K) →ₗ[K] (Fin L.length → K) where
  toFun x i := Q (L.get i) (extend s x)
  map_add' x y := by
    have eq : extend s (x+y) = extend s x + extend s y := by
      funext i; by_cases hi : i ∈ s <;> simp [extend,hi]
    funext i
    exact (congrArg (Q _) eq).trans (l.add ..)
  map_smul' a x := by
    have eq : extend s (a • x) = a • extend s x := by
      funext i; by_cases hi : i ∈ s <;> simp [extend,hi]
    funext i
    exact (congrArg (Q _) eq).trans (l.smul ..)

theorem Free.length (h : Free Q L) (l : Linear Q) {s : Finset X}
    (ok : ∀ e ∈ L, Local Q s e) : L.length ≤ s.card := by
  have sur : Function.Surjective (table l s L) := by
    intro b
    obtain ⟨z,hz⟩ := h.surjective l b
    refine ⟨fun i => z i.val,?_⟩
    funext i
    rw [← hz i]
    apply ok _ (L.get_mem i)
    intro j hj
    simp [extend,hj]
  have a := LinearMap.finrank_range_le (table l s L)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_coe,Fintype.card_fin] at a
  exact a

theorem Free.induced (h : Free Q L) (l : Linear Q) {s : Finset X} (p : E → Bool)
    (ok : ∀ e ∈ L, p e → Local Q s e) : (L.filter p).length ≤ s.card := by
  apply (h.sub List.filter_sublist).length l
  intro e he
  exact (List.mem_filter.mp he).elim (ok e)

end
end FastLDMI.Blocking.Sparse
