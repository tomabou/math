import Rank2.Internal.Safeguard

/-! A linear alphabet suffices for every step of the three-site
obstruction. None of these tests require a symbolic polynomial at
run time. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Pencil Transfer
open Forest (Tree)
open Polynomial

variable {m n d : ℕ} {K : Type} [Field K] {s : Support m} {T : Tree s}
    {r i j : Fin m} {x : K} {a : Left m K} {b : Right m K} {B S : Mid m K} {u : Fin m → K}

theorem guard_trio (r i j : Fin m) {P : Fin m → K → Prop}
    (h : ∀ k, Guard (P k) n) :
    Guard (fun x => ∀ k, trio r i j k = true → P k x) (n+n+n) := by
  refine (((h r).band (h i)).band (h j)).imp ?_
  intro x hx k hk
  rcases mem_trio.mp hk with rfl | rfl | rfl
  · exact hx.1.1
  · exact hx.1.2
  · exact hx.2

theorem preserves_trio (B : Mid m K) (b : Right m K) (r i j : Fin m) :
    Guard (fun x => regular B (scales (spike r x)) → Keeps B (step B r x) b (trio r i j)) 81 := by
  let P := fun k l x => regular B (scales (spike r x)) → wedge B b k l ≠ 0 →
    wedge (moved B r x) (rhs B b r x) k l ≠ 0
  let Q := fun k x => ∀ l, trio r i j l = true → P k l x
  have hh := guard_trio r i j (P := Q) (fun k =>
    guard_trio r i j (P := P k) (fun l => edge_guard B b r k l))
  exact hh.imp (fun _ hx hr k l hk hl => hx k hk l hl hr)

theorem witness_guard (h : Witness a B b u) (r : Fin m) :
    Guard (fun x => Witness a B b (Function.update u r x)) 5 := by
  have he := h
  rw [← Function.update_eq_self r u] at he
  have hd := Guard.of_sample (den_bound B r u) (den_regular.mpr he.1)
  have hs := Guard.of_sample scalar_bound ((scalar_test he.1).mpr he)
  exact (hd.band hs).imp (fun _ hx => (scalar_test (den_regular.mp hx.1)).mp hx.2)

theorem move_guard (h : Safe T B b) (hw : Witness (T.predicted B b) B b u)
    (hd : trio r i j ≤ s) (hu : Supported (trio r i j) u) :
    Guard (fun x => Move T B b u (trio r i j) r x (step B r x)) (112 + 84*m) := by
  obtain ⟨p,hp,h₀,he⟩ := residual_guard h hw hu
  have hh := (((safe_guard h r).band (preserves_trio B b r i j)).band
    (witness_guard hw r)).band (Guard.of_sample hp h₀)
  refine (hh.imp (g := fun x => Move T B b u (trio r i j) r x (step B r x)) ?_).mono (by omega)
  intro x hx
  obtain ⟨⟨⟨⟨hx,ha⟩,hk⟩,hw'⟩,hg⟩ := hx
  exact ⟨of_regular hx.1,hx.2,ha.mono hd,hw',he x hx hg,hk hx.1⟩

theorem pick_move (h : Safe T B b) (hw : Witness (T.predicted B b) B b u)
    (hd : trio r i j ≤ s) (hu : Supported (trio r i j) u)
    {z : Fin d → K} (hz : Function.Injective z) (hn : 112 + 84*m < d) :
    ∃ k, Move T B b u (trio r i j) r (z k) (step B r (z k)) :=
  (move_guard h hw hd hu).choose hz hn

end Rank2.Internal.Bridge
