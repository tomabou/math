import Rank2.Direct.Witness

/-! If fixed rows still reach the two endpoint sites, any equation
valid in the restriction survives motion of the starting row. -/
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

def Anchor (B : Matrix T T K) (D : Matrix T J K) (x : Fin m → K) (i : Fin m) :=
  ∃ v, Quiet B D v ∧ Hits v i ∧ ∀ j, x j ≠ 0 → ¬ Hits v j

theorem ClassAt.stationary (h : ClassAt B D i s)
    (ha : Quiet B D a) (hv : Anchor B D x i) (n : ℕ) :
    Quiet B D (cut (jet B x a n) s) := by
  obtain ⟨v,hq,hi,hd⟩ := hv
  apply quiet_still h ha _ n
  intro w hw r hr
  by_contra he
  have hf := (h.line hw hq).carry (hi.in_cut h.mem) he
  exact hd r.1 hr ⟨r.2,(cut_hit hf).2⟩

variable {c : K}

theorem cross_half (ha : Quiet B D a) (he : Anchor B D x e.1)
    (hl : ∀ v, Quiet B D v → v e = c * v r)
    (hne : jet B x a n e ≠ 0) : jet B x a n e = c * jet B x a n r := by
  by_cases h : e = r ∧ c = 1
  · rw [h.1,h.2,one_mul]
  obtain ⟨s,hs⟩ := (class_or_free B D e.1).resolve_right (by
    intro hf
    have ht := hl _ (hf e.2)
    change (Pi.single e (1:K) : T → K) e = c * (Pi.single e (1:K) : T → K) r at ht
    by_cases hh : e = r
    · exact h ⟨hh,by simpa [hh] using ht.symm⟩
    · simp [Pi.single_eq_of_ne (Ne.symm hh)] at ht)
  have hh := hl _ (hs.stationary ha he n)
  cases hsr : s r.1
  · simp only [cut,hs.mem,hsr,ite_true,Bool.false_eq_true,ite_false,mul_zero] at hh
    exact (hne hh).elim
  · simpa [cut,hs.mem,hsr] using hh

theorem cross_at (ha : Quiet B D a) (he : Anchor B D x e.1)
    (hr : c ≠ 0 → Anchor B D x r.1)
    (hl : ∀ v, Quiet B D v → v e = c * v r)
    (hx : regular B (scales x)) : trail B x a e = c * trail B x a r := by
  apply trail_relation hx (le_refl _)
  intro n _
  by_cases hh : jet B x a (n+1) e = 0
  · rw [hh]
    by_contra hn
    obtain ⟨hc,hr'⟩ := mul_ne_zero_iff.mp (Ne.symm hn)
    have ht := cross_half ha (hr hc) (c:=c⁻¹)
      (fun v hv => by rw [hl _ hv,inv_mul_cancel_left₀ hc]) hr'
    exact hr' (by rw [ht,hh,mul_zero])
  exact cross_half ha he hl hh
end Rank2.Reach
