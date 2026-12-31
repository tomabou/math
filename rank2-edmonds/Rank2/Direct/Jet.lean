import Rank2.Direct.Class

/-! First terms of an outgoing row along an arbitrary numerical ray. -/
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


def Hits (v : T → K) (i : Fin m) := ∃ c, v (i,c) ≠ 0
def jet (B : Matrix T T K) (x : Fin m → K) (v : T → K) (n : ℕ) :=
  v ᵥ* (scales x * B)^n

@[simp] theorem jet_zero (B : Matrix T T K) (x : Fin m → K) (v : T → K) :
    jet B x v 0 = v := by simp [jet]

theorem jet_next (B : Matrix T T K) (x : Fin m → K) (v : T → K) (n : ℕ) :
    jet B x v (n+1) = jet B x v n ᵥ* scales x ᵥ* B := by
  simp only [jet,pow_succ,vecMul_vecMul,Matrix.mul_assoc]

theorem is_cut (v : T → K) (s : Support m) : v ᵥ* mask s K = cut v s := by
  funext r
  cases he : s r.1 <;> simp [mask,vecMul_diagonal,cut,he]

theorem ClassAt.next (h : ClassAt B D i s) (hv : Quiet B D v)
    (n : ℕ) (hz : ∀ r : T, x r.1 ≠ 0 → cut (jet B x v n) s r = 0) :
    Quiet B D (cut (jet B x v (n+1)) s) := by
  have he := (h.split hv).step (x:=x) n (by
    apply Matrix.ext
    intro p r
    change ((jet B x v n ᵥ* mask s K) ᵥ* scales x) r = 0
    rw [is_cut,scales,vecMul_diagonal]
    by_cases hr : x r.1 = 0
    · exact mul_eq_zero_of_right _ hr
    · exact mul_eq_zero_of_left (hz r hr) _)
  have ht := (quiet_iff _).mp he ()
  rw [← cut_row] at ht
  exact ht

theorem quiet_still (h : ClassAt B D i s) (hv : Quiet B D v)
    (hz : ∀ c, Quiet B D c → ∀ r : T, x r.1 ≠ 0 → cut c s r = 0) (n : ℕ) :
    Quiet B D (cut (jet B x v n) s) := by
  induction n with
  | zero => rw [jet_zero]; exact h.project hv
  | succ n ih =>
    apply h.next hv
    intro r hr
    have hh := hz _ ih r hr
    cases he : s r.1 <;> simp [cut,he] at hh ⊢
    exact hh

structure Lead (B : Matrix T T K) (x : Fin m → K) (v : T → K) (i : Fin m) (p : ℕ) : Prop where
  hit : Hits (jet B x v p) i
  low : ∀ n, n < p → ¬ Hits (jet B x v n) i

structure First (B : Matrix T T K) (x : Fin m → K) (v : T → K) (s : Support m) (p : ℕ) : Prop where
  ne : cut (jet B x v p) s ≠ 0
  low : ∀ n, n < p → cut (jet B x v n) s = 0

variable {p q n : ℕ}

theorem First.quiet (h : ClassAt B D i s) (hv : Quiet B D v) (hf : First B x v s p) :
    Quiet B D (cut (jet B x v p) s) := by
  cases p with
  | zero => rw [jet_zero]; exact h.project hv
  | succ p =>
    apply h.next hv
    rw [hf.low _ (Nat.lt_succ_self _)]
    simp

theorem Hits.in_cut (h : Hits v i) (hs : s i = true) : cut v s ≠ 0 := by
  obtain ⟨c,hc⟩ := h
  intro he
  apply hc
  simpa [cut,hs] using congrFun he (i,c)

theorem Lead.first (h : Lead B x v i p) (hs : s i = true) :
    ∃ n, n ≤ p ∧ First B x v s n := by
  classical
  have hh : ∃ n, cut (jet B x v n) s ≠ 0 := ⟨p,h.hit.in_cut hs⟩
  refine ⟨Nat.find hh,Nat.find_min' hh (h.hit.in_cut hs),Nat.find_spec hh,fun n hn => ?_⟩
  exact not_not.mp (Nat.find_min hh hn)

theorem Lead.le (h : Lead B x v i p) (he : Hits (jet B x v n) i) : p ≤ n :=
  le_of_not_gt (fun hl => h.low n hl he)

theorem cut_hit (he : cut v s r ≠ 0) : s r.1 = true ∧ v r ≠ 0 := by
  cases hr : s r.1 <;> simp [cut,hr] at he ⊢
  exact he

theorem First.lead (hf : First B x v s p) (hr : cut (jet B x v p) s r ≠ 0) :
    Lead B x v r.1 p where
  hit := ⟨r.2,(cut_hit hr).2⟩
  low _n hn he := he.in_cut (cut_hit hr).1 (hf.low _ hn)
end Rank2.Reach
