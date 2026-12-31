import Rank2.Internal.Mask

/-! A dynamically truncated universal scan. Every invocation charges
the actual packed length. The unused tail has no cost. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Frag

variable {m k w : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {x : D K} {h : ℕ}

def serial (len : Code D Index) (p : Fin m → Code D Flag) :
    (n l : ℕ) → n+l = m → Code D Flag
  | _,0,_ => .flag true
  | n,l+1,_ => .cond (.le len (.number n)) (.flag true)
      (both (p ⟨n,by omega⟩) (serial len p (n+1) l (by omega)))

theorem serial_ok {len : Code D Index} {p : Fin m → Code D Flag} {P : Fin m → Prop}
    (hl : Cost g len x k 0 0) (hp : ∀ i, Tests g (p i) x (P i) w h)
    (_hk : k ≤ m) (n l : ℕ) (e : n+l = m) :
    Tests g (serial len p n l e) x (∀ i : Fin m, n ≤ i.val → i.val < k → P i)
      ((k-n)*(w+5)+4) h := by
  induction l generalizing n with
  | zero =>
    rw [serial]
    exact (Tests.make (Cost.flag g x true) (by
      simp only [true_iff]; intro i hi hi'; omega)).weaken (by omega) (Nat.zero_le _)
  | succ l ih =>
    rw [serial]
    have ht := hl.le (Cost.number g x n)
    let i : Fin m := ⟨n,by omega⟩
    by_cases hn : k ≤ n
    · have hf :=ht.pos (q := both (p i) (serial len p (n+1) l (by omega))) hn
        (Cost.flag g x true)
      exact (Tests.make hf (by
        simp only [true_iff]; intro j hj hj'; omega)).weaken (by omega) (Nat.zero_le _)
    have hf := (hp i).both (ih (n+1) (by omega))
    obtain ⟨b,hb,he⟩ := hf
    have hh := ht.neg (p := .flag true) hn hb
    refine (Tests.make hh (he.trans ?_)).weaken ?_ (by omega)
    · constructor
      · rintro ⟨hi,hr⟩ j hj hj'
        by_cases hji : j.val = n
        · exact (show j = i from Fin.ext hji) ▸ hi
        exact hr j (by omega) hj'
      · intro hall
        exact ⟨hall i le_rfl (by change n < k; omega),fun j hj => hall j (by omega)⟩
    · rw [show k-n = k-(n+1)+1 by omega,Nat.succ_mul]
      omega

end Rank2.Internal.Cut

