import FastLDMI.Arms.TJ.Loom.Join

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

theorem grade_exists (q : Mono t price x) (p : Supp t x) (w : t ⊆ s) :
    ∃ z, Fiber s price z x ∧ Supp s x := by
  by_cases a : ∃ i, x i ≠ 0
  · obtain ⟨i,e⟩ := a
    have y : ∀ j, x j ≠ 0 → j ∈ t :=
      fun j k => Classical.byContradiction fun b => k (p j b)
    exact ⟨_,fun j _ k => q _ (y j k) k _ (y i e) e,p.mono w⟩
  exact ⟨0,fun j _ k => (a ⟨_,k⟩).elim,p.mono w⟩

theorem Links.grade (z : Links h B s D m c v tgt l N P) (y : Colors B s price)
    (a : X ∈ P) (u : X.site.zone ⊆ s) (b : X.site.pivot ∈ s)
    {i : Fin n} (k : i ∈ X.full) :
    ∃ j, Fiber s price j (v i) ∧ Supp s (v i) := by
  induction z with
  | nil => simp at a
  | @cons l N P Y o d G pos p w h t ih =>
    rcases List.mem_cons.mp a with e|e
    · subst Y
      rcases mem_insert.mp k with rfl|r
      · rw [h.base,Site.base]
        refine ⟨price X.site.pivot,?_,?_⟩
        · intro j _ n
          by_cases e : j = X.site.pivot
          · rw [e]
          exact (n (by simp [e])).elim
        intro j g
        simp [show j ≠ X.site.pivot from fun e => g (e ▸ b)]
      obtain ⟨p',rfl⟩ := (w.hit _).mp r
      rw [h.vec]
      exact grade_exists (p.uniform _ y _) (p.rule.inside _).1 u
    exact ih e

theorem Links.tones (z : Links h B s D m c v tgt 0 N P) (y : Colors B s price)
    (a : March h B s (sites P) ∅) :
    ∃ Q : Fin n → ℤ, (∀ i, Fiber s price (Q i) (v i)) ∧ (∀ i, Supp s (v i)) := by
  have e (i : Fin n) : ∃ q, Fiber s price q (v i) ∧ Supp s (v i) := by
    obtain ⟨X,b,u⟩ := z.all i
    obtain ⟨r,l,_⟩ := a.member (X:=X.site) (List.mem_map_of_mem b)
    exact z.grade y b l (l r.mem) u
  choose Q g t using e
  exact ⟨Q,g,t⟩

theorem contact {z : ℤ} (a : Fiber s price z x) (b : Supp s x)
    (k : r ⬝ᵥ x ≠ 0) : ∃ i ∈ s, r i ≠ 0 ∧ price i = z := by
  obtain ⟨i,_,y⟩ := exists_ne_zero_of_sum_ne_zero k
  have w := right_ne_zero_of_mul y
  have v : i ∈ s := Classical.byContradiction fun m => w (b i m)
  exact ⟨i,v,left_ne_zero_of_mul y,a i v w⟩

end Loom

end
end FastLDMI.Arms.TJ
