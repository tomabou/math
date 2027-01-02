import NR15.DP.Accounts

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


variable {s₀ : ℕ → ℕ} {k : ℕ} {C : Cut V R A}

/-- In the second type of group a successful pivot may expose a new
column at each later copy of its input. Include all these continuations
when deciding which tickets can be charged to the successful path. -/
inductive Wake (s : ℕ → ℕ) (R V : Finset ℕ) (A : Columns F)
    (a b : Col F) (P : Finset ℕ) : ℕ → Prop where
  | source {i : ℕ} (hi : i ∈ R) (ni : i ∉ P) (hv : i ∉ V) : Wake s R V A a b P i
  | next {i j : ℕ} {x : Col F} (hi : Wake s R V A a b P i) (hj : j ∈ R) (nj : j ∉ P)
      (v : j ∈ V) (p : Project V A a b P i x) (e : act P i x (A j) ≠ 0) :
      Wake s R V A a b P j
  | copy {i j : ℕ} {x : Col F} (hi : Wake s R V A a b P i) (hj : j ∈ R) (nj : j ∉ P)
      (v : j ∈ V) (p : Project V A a b P i x) {k : ℕ} (kp : k ∈ P) (kv : k ∈ V) (lt : k < j)
      (id : s k = s j) (eq : ∀ u ∈ R, A k u = A j u) (nz : x k ≠ 0) :
      Wake s R V A a b P j

def awake (s : ℕ → ℕ) (R V : Finset ℕ) (A : Columns F) (a b : Col F)
    (P : Finset ℕ) := by classical exact R.filter (Wake s R V A a b P)

theorem Wake.row (r : Wake s₀ R V A a b P i) : i ∈ R ∧ i ∉ P := by
  cases r with
  | source h l _ | next _ h l | copy _ h l => exact ⟨h,l⟩

theorem mem_awake : i ∈ awake s₀ R V A a b P ↔ Wake s₀ R V A a b P i := by
  classical
  rw [awake,mem_filter]
  exact ⟨And.right,fun x => ⟨x.row.1,x⟩⟩

theorem Reach.wake (h : Reach R V A a b P i) (s₀) : Wake s₀ R V A a b P i := by
  induction h with
  | source hi ni hv => exact .source hi ni hv
  | next _ hj nj v p e ih => exact .next ih hj nj v p e

theorem Wake.map (h : Wake s₀ R V A a b P i)
    (l : ∀ j, Wake s₀ R V A a b P j → ∀ z, Project V A a b P j z → Project V A c d P j z) :
    Wake s₀ R V A c d P i := by
  induction h with
  | source hi ni hv => exact .source hi ni hv
  | next hi hj nj v p e ih => exact .next ih hj nj v (l _ hi _ p) e
  | copy hi hj nj v p kp kv lt id eq nz ih => exact .copy ih hj nj v (l _ hi _ p) kp kv lt id eq nz

theorem Wake.outside (u : Wake s₀ R V A a b P i) (h : Pair V A a b P)
    (pr : P ⊆ R) (w : C.Tag a) : i ∉ C.part := by
  induction u with
  | source _ _ hv => exact fun k => hv (C.sub k)
  | next hi _ _ _ p e ih => exact fun k => e (p.kill h pr w ih hi.row.1 (C.member k))
  | @copy i j x hi _ _ _ p k kp kv _ _ eq nz ih =>
    intro y
    obtain ⟨t,v⟩ := C.member y
    have z : C.Tag (A k) := ⟨t,fun u m l => (eq u m).trans (v u m l)⟩
    obtain ⟨D,l,e⟩ := C.add kv (pr kp) z
    have n : i ∉ D.part := by
      rw [e]
      exact fun b => (mem_insert.mp b).elim (fun a => hi.row.2 (a ▸ kp)) ih
    exact nz (p.blind h pr (w.up l) n hi.row.1 k
      (mem_inter.mpr ⟨kp,by rw [e];exact mem_insert_self ..⟩))

theorem Miss.sleep (m : Miss R V A a (A i)) (hv : i ∈ V)
    (h : Pair V A a b P) (sub : P ⊆ R) (r : Wake s₀ R V A a b P i) : False := by
  obtain ⟨D,u,v⟩ := m
  obtain ⟨B,l,e⟩ := D.add hv r.row.1 v
  exact r.outside h sub (u.up l) (by rw [e];exact mem_insert_self ..)


end NR15.DP
