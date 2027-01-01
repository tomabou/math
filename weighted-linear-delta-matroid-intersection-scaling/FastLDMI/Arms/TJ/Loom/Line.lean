import FastLDMI.Arms.TJ.Loom.Tag

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

theorem Links.restrict (z : Links h B s D m c v tgt l N P)
    (a : March h B t (sites P) ∅) (u : t ⊆ s) (w : blank (erased D m s) r) :
    Marked d s D m l N (TF.row v r) := by
  induction z generalizing t with
  | nil =>
    intro i g
    omega
  | @cons l N P X o b G pos y q p z ih =>
    change March h B t (X.site::sites P) ∅ at a
    obtain ⟨t,_,rfl,_,k⟩ := a.step
    rw [marked_iff y q]
    refine ⟨?_,?_,ih k (subset_trans subset_union_right u)⟩
    · intro b
      rw [TF.row,p.base,Site.base,Star.dot_unit]
      exact w _ b
    intro i e
    rw [TF.row,p.vec]
    exact y.dead (subset_trans subset_union_left u) w e

theorem same_dot (w : Supp t x) (n : ∀ i ∈ t, r i = f i) : r ⬝ᵥ x = f ⬝ᵥ x := by
  apply sum_congr rfl
  intro i _
  by_cases a : i ∈ t
  · rw [n i a]
  simp [w i a]

theorem support (q : Inlet h B v tgt X) (a : X.site.Active h B)
    {i : Fin n} (u : i ∈ X.full) : Supp X.site.zone (v i) := by
  rcases mem_insert.mp u with rfl|e
  · rw [q.base,Site.base]
    intro j b
    simp [show j ≠ X.site.pivot from fun e => b (e ▸ a.mem)]
  exact (q.inside _ e).1

theorem Links.supported (z : Links h B s D m c v tgt l N P)
    (a : March h B t (sites P) ∅) {i : Fin n} (e : l ≤ i.val) :
    Supp t (v i) := by
  obtain ⟨X,l,v⟩ := (z.used _).mp e
  obtain ⟨x,g,_⟩ := a.member (X:=X.site) (List.mem_map_of_mem l)
  exact (support (z.ready _ l) x v).mono g

end Loom

end
end FastLDMI.Arms.TJ
