import Rank2.Direct.Krylov

/-! Extracting the first order reached, and a common minimum. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal
variable {v u a b : Line m → K} {e r : Line m}
variable {p q n k : ℕ}


theorem trail_relation (h : regular B (scales x)) (hr : (scales x).rank ≤ p)
    {c : K} (hl : ∀ n < p, jet B x a (n+1) e = c * jet B x a (n+1) r) :
    trail B x a e = c * trail B x a r := by
  apply Submodule.span_induction (p:=fun w _ => w e = c * w r)
    _ _ _ _ (trail_mem h a hr)
  · rintro _ ⟨j,hj,rfl⟩; exact hl j hj
  · simp
  · intro u v _ _ hu hv; simp [hu,hv,mul_add]
  · intro s v _ hv; simp [hv,mul_left_comm]

theorem hit_order (h : regular B (scales x)) (hr : (scales x).rank ≤ p)
    (hh : Hits (trail B x a) i) : ∃ n ≤ p, Hits (jet B x a n) i := by
  by_contra! he
  obtain ⟨c,hc⟩ := hh
  apply hc
  have hu : trail B x a (i,c) = (0:K) * trail B x a (i,c) := by
    apply trail_relation h hr
    intro n hn
    rw [zero_mul]
    exact not_not.mp fun hne => he _ hn ⟨c,hne⟩
  simpa using hu

theorem hit_lead (h : regular B (scales x)) (hr : (scales x).rank ≤ p)
    (hh : Hits (trail B x a) i) : ∃ n ≤ p, Lead B x a i n := by
  classical
  obtain ⟨k,hk,hk'⟩ := hit_order h hr hh
  have hx : ∃ n, Hits (jet B x a n) i := ⟨k,hk'⟩
  exact ⟨Nat.find hx,(Nat.find_min' hx hk').trans hk,Nat.find_spec hx,
    fun _ hn => Nat.find_min hx hn⟩

theorem rank_scales (s : Support m) (hx : ∀ i, x i ≠ 0 → s i = true) :
    (scales x).rank ≤ 2 * Fintype.card {i // s i = true} := by
  classical
  rw [scales,rank_diagonal]
  rw [show 2 * Fintype.card {i // s i = true} = Fintype.card (Fin 2 × {i // s i = true}) by simp]
  apply Fintype.card_le_of_injective (fun r => (r.val.2,⟨r.val.1,hx _ r.property⟩))
  exact fun r t he => Subtype.ext <| Prod.ext (congrArg (fun p => p.2.val) he) (congrArg Prod.fst he)

end Rank2.Reach
