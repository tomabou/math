import NR15.DP.Compare

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

/-- The coefficients of a row on the pivot rows restricted to the
selected columns. The action is only observable on those rows. -/
structure Project (V : Finset ℕ) (A : Columns F) (a b : Col F)
    (P : Finset ℕ) (i : ℕ) (x : Col F) : Prop where
  transit : ∀ j ∈ P ∩ V, read P x (A j) = A j i
  first : read P x a = a i
  second : read P x b = b i

def act (P : Finset ℕ) (i : ℕ) (x c : Col F) := c i - read P x c

theorem read_diff (P : Finset ℕ) (x y a : Col F) :
    read P (x-y) a = read P x a - read P y a := by
  simp only [read,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem Pair.project (h : Pair V A a b P) (i : ℕ) : ∃ x, Project V A a b P i x := by
  obtain ⟨x,g,u,w⟩ := h.interpolate (fun j => A j i) (a i) (b i)
  exact ⟨x,g,u,w⟩

theorem Project.unique (h : Pair V A a b P) (u : Project V A a b P i x)
    (w : Project V A a b P i y) : ∀ j ∈ P, x j = y j := by
  have e := h.inject (x-y) (by
    intro j hj
    rw [read_diff,u.transit _ hj,w.transit _ hj,sub_self])
    (by rw [read_diff,u.first,w.first,sub_self]) (by rw [read_diff,u.second,w.second,sub_self])
  exact fun j hj => sub_eq_zero.mp (e j hj)

theorem Project.act_eq (h : Pair V A a b P) (u : Project V A a b P i x)
    (w : Project V A a b P i y) (c : Col F) : act P i x c = act P i y c := by
  unfold act
  rw [read_congr (u.unique h w) (a:=c) (c:=c) (fun _ _ => rfl)]

theorem Project.swap (u : Project V A a b P i x) : Project V A b a P i x :=
  ⟨u.transit,u.second,u.first⟩

theorem Project.sub (u : Project V A a b P i x) (t : F) :
    Project V A a (b - t • a) P i x :=
  ⟨u.transit,u.first,by rw [read_sub,u.second,u.first]; rfl⟩

theorem Project.zeros (u : Project V A a b P i x) (h : Pair V A a b P)
    (z : ∀ j ∈ P ∩ V, A j i = 0) (v : a i = 0) (w : b i = 0) :
    Vanish P x := h.inject _ (fun j hj => (u.transit j hj).trans (z j hj))
      (u.first.trans v) (u.second.trans w)

/-- Reachability in the residual graph, without assuming it acyclic. -/
inductive Reach (R V : Finset ℕ) (A : Columns F) (a b : Col F) (P : Finset ℕ) :
    ℕ → Prop where
  | source {i : ℕ} (hi : i ∈ R) (ni : i ∉ P) (hv : i ∉ V) : Reach R V A a b P i
  | next {i j : ℕ} {x : Col F} (hi : Reach R V A a b P i) (hj : j ∈ R) (nj : j ∉ P)
      (v : j ∈ V) (p : Project V A a b P i x) (e : act P i x (A j) ≠ 0) :
      Reach R V A a b P j

theorem Reach.row (h : Reach R V A a b P i) : i ∈ R ∧ i ∉ P := by
  cases h with
  | source hi ni _ => exact ⟨hi,ni⟩
  | next _ hj nj => exact ⟨hj,nj⟩

theorem Reach.map (h : Reach R V A a b P i)
    (l : ∀ j, Reach R V A a b P j → ∀ z, Project V A a b P j z → Project V A c d P j z) :
    Reach R V A c d P i := by
  induction h with
  | source hi ni hv => exact .source hi ni hv
  | next hi hj nj v p e ih => exact .next ih hj nj v (l _ hi _ p) e

def Forward (R V : Finset ℕ) (A : Columns F) (a b : Col F) (P : Finset ℕ) : Prop :=
  ∀ i, Reach R V A a b P i → ∀ x, Project V A a b P i x → ∀ j ∈ P, j ≤ i → x j = 0

theorem Forward.transfer (u : Forward R V A c d P)
    (l : ∀ j, Reach R V A a b P j → ∀ z, Project V A a b P j z → Project V A c d P j z) :
    Forward R V A a b P := fun i hi x p => u i (hi.map l) x (l i hi x p)

theorem Forward.swap (u : Forward R V A a b P) : Forward R V A b a P :=
  u.transfer fun _ _ _ p => p.swap

theorem Forward.unsub (u : Forward R V A a (b-t • a) P) : Forward R V A a b P :=
  u.transfer fun _ _ _ p => p.sub t

theorem Project.kill (u : Project V A a b P i x) (h : Pair V A a b P) (pr : P ⊆ R)
    {C : Cut V R A} (w : C.Tag a) (ni : i ∉ C.part) (hr : i ∈ R)
    (e : C.Tag c) : act P i x c = 0 := by
  obtain ⟨r,k⟩ := w
  obtain ⟨s,v⟩ := e
  have q := h.inside pr C.sub C.rank k x (read (P \ C.part) x C.out - C.out i)
    (by
      intro j hj
      have hp := (mem_inter.mp hj).1
      have hj' := (mem_inter.mp hj).2
      have p := u.transit j (mem_inter.mpr ⟨hp,C.sub hj'⟩)
      rw [(C.rank j hj').split pr,C.rank j hj' i hr ni] at p
      rw [mul_sub,sub_add_eq_add_sub,p,sub_self])
    (by
      have p := u.first
      rw [k.split pr,k _ hr ni] at p
      rw [mul_sub,sub_add_eq_add_sub,p,sub_self])
  rw [act,v.split pr,q.2.left,add_zero,sub_eq_zero.mp q.1,v i hr ni,sub_self]

theorem Reach.outside (u : Reach R V A a b P i) (h : Pair V A a b P)
    (pr : P ⊆ R) {C : Cut V R A} (w : C.Tag a) : i ∉ C.part := by
  induction u with
  | source _ _ hv => exact fun k => hv (C.sub k)
  | next hi hj nj v p e ih =>
    exact fun k => e (p.kill h pr w ih hi.row.1 (C.member k))

end NR15.DP
