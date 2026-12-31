import Rank2.Forest.GridMove

/-! A complete panel and its invariants. Only point coordinates persist
between eliminations, so the height budget does not grow with panel length. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Pencil Transfer Internal Large Large.Scheme Run Code

variable {K : Type} [Field K] {m k N w H G b : ℕ} {x y z : Fin m → K}
    {D : Mid k K} {α : K} {g : Gauge K} {σ : Fin k ↪ Fin m}

structure Progress (α : K) (x y : Fin m → K) : Prop where
  zero : ∀ i, x i = 0 → y i = 0
  kept : ∀ i, Allowed α (x i) → Allowed α (y i)

theorem Progress.refl (α : K) (y : Fin m → K) : Progress α y y :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem Progress.trans (h : Progress α x y) (e : Progress α y z) : Progress α x z :=
  ⟨fun i h₀ => e.zero i (h.zero i h₀),fun i hi => e.kept i (h.kept i hi)⟩

theorem Progress.amend {v : K} {i : Fin m} (h₀ : y i = 0 → v = 0)
    (hv : Allowed α v) : Progress α y (Function.update y i v) := by
  constructor
  · intro j hj
    by_cases he : j = i
    · subst j
      exact (Function.update_self ..).trans (h₀ hj)
    · rwa [Function.update_of_ne he]
  · intro j hj
    by_cases he : j = i
    · rwa [he,Function.update_self]
    · rwa [Function.update_of_ne he]

variable [DecidableEq K]

theorem loop_ok (u : Scheme N w H G) (hk : Fintype.card (Line k) ≤ N)
    (hD : Small g b D) (ha : Third α) (hb : 2 ≤ b) (hc : height g α ≤ b)
    (hx : Stage.Bounded g b x) (hy : Stage.Bounded g b y) (hr : good D σ x y)
    (l : List (Fin k)) :
    ∃ z, Meets ((Code.loop (move u σ) l).run (height g) ((D,x,α),y))
      ((D,x,α),z) (l.length * moveW w) (roof N H G b 5) ∧ Stage.Bounded g b z ∧
      good D σ x z ∧ Progress α y z ∧ (∀ i ∈ l, Allowed α (z (σ i))) ∧
      (∀ j, j ∉ Set.range σ → z j = y j) := by
  induction l generalizing y with
  | nil => exact ⟨y,⟨rfl,Nat.zero_le _,Nat.zero_le _⟩,hy,hr,Progress.refl ..,
      by simp,fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨v,he,hg,hv,h₀⟩ := move_ok u hk hD ha hb hx hy hr i
    obtain ⟨z,hl,hz,hd,hp,ho,hn⟩ :=
      ih (amend_height hy (allowed_height hb hc hv) (σ i)) hg
    refine ⟨z,?_,hz,hd,(Progress.amend h₀ hv).trans hp,?_,?_⟩
    · rw [Code.loop,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact (seq_meets he hl).weaken le_rfl (max_le le_rfl le_rfl)
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hh
      · exact hp.kept _ (by rwa [Function.update_self])
      · exact ho _ hh
    · intro j hj
      rw [hn j hj,Function.update_of_ne (show j ≠ σ i from fun e => hj ⟨i,e.symm⟩)]

end Rank2.Triple
