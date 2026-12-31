import Rank2.Internal.Boolean
import Rank2.Internal.Growth

/-! All costs of the Boolean product including the auxiliary table load. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.BoolMM
open Code Run Cut

variable {m w h W H p : ℕ} {K : Type} [Field K] [DecidableEq K] {A : Wire} {x : A K}
    {g : Gauge K} {E F : Relation m} {q : MM.Product (Fin m) (Fin m) (Fin m)}

def direct (q : MM.Product (Fin m) (Fin m) (Fin m)) : Product m :=
  .seq (.pair (.seq .fst (encode m)) (.seq .snd (encode m))) (.seq q (decode m))

def cost (m w : ℕ) := m*(m*8+2)+m*(m*8+2)+(w+m*(m*9+2))

theorem direct_ok [Fact p.Prime] (hp : m < p) (hq : MM.Valid q w h) (E F : Relation m) :
    Meets ((direct q).run (height (none : Gauge (ZMod p))) (Scc.bits E,Scc.bits F))
      (Scc.bits (paths E F)) (cost m w) (h+2) := by
  let L := ZMod p
  have h₁ := encode_ok (K := L) E
  have h₂ := encode_ok (K := L) F
  have hy := ((Cost.fst (small none E) _).seq h₁).pair ((Cost.snd _ (small none F)).seq h₂)
  have ht (R : Relation m) : Panel none 1 0 (matrix L R) :=
    ⟨one_ne_zero,ValidScale.one _,fun _ _ => ⟨one_ne_zero,ValidScale.one _,fun f hf => absurd hf (by simp)⟩⟩
  have hz := (hq L none (ht E) (ht F)).1
  exact (seq_meets hy.run (seq_meets hz (decode_ok hp E F).run)).weaken
    (by norm_num [cost]) (by omega)

def execute (p : ℕ) [Fact p.Prime] (q : Product m) : Product m :=
  .seq (.pair (Finite.load (ZMod p)) .arg) (Finite.compile (ZMod p) q)

def Valid (q : Product m) (w : ℕ) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (E F : Relation m),
    Cost g q (Scc.bits E,Scc.bits F) (Scc.bits (paths E F)) w 0

theorem execute_ok [Fact p.Prime] (hp : m < p) (hq : MM.Valid q w h) :
    Valid (execute p (direct q)) (Finite.price p + 4*cost m w) := by
  intro K _ _ g E F
  have hh := direct_ok hp hq E F
  have hy := (Finite.load_ok (ZMod p) (A := request m) g (Scc.bits E,Scc.bits F)).pair
    (Cost.arg (A := request m) (g := g) (x := (Scc.bits E,Scc.bits F)) (h := 0)
      ⟨small g E,small g F⟩)
  rw [ZMod.card,Nat.add_zero] at hy
  have hx := Finite.compile_ok g (direct q) (L := ZMod p) (Scc.bits E,Scc.bits F)
  rw [hh.1] at hx
  exact hy.seq (hx.weaken (Nat.mul_le_mul_left _ hh.2.1) le_rfl)

def Speed (s : ℝ) :=
  ∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, ∃ (q : Product m) (w : ℕ),
    Valid q w ∧ (w:ℝ) ≤ D*((1+m:ℕ):ℝ)^s

theorem speed {s : ℝ} (hs : 2 ≤ s) (h : MM.Speed 1 1 1 s) : Speed s := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨200+4*C,by positivity,?_⟩
  intro m
  obtain ⟨p,hp,ht,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (1+m) (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have he : Fintype.card (Fin m) ≤ MM.side (1+m) 1 := by
    rw [Fintype.card_fin,MM.side,Real.rpow_one,Nat.ceil_natCast]
    omega
  obtain ⟨q,w,hq,hw⟩ := h (1+m) (by omega) (Fin m) (Fin m) (Fin m) he he he
  refine ⟨_,_,execute_ok (p := p) (by omega : m < p) hq,?_⟩
  have hn : Finite.price p + 4 * cost m w ≤ 200 * (1+m)^2 + 4*w := by
    unfold Finite.price cost
    nlinarith
  apply (Nat.cast_le (α := ℝ) |>.mpr hn).trans
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,add_mul,mul_assoc (4:ℝ)]
  norm_num only [Nat.cast_ofNat]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_right 1 m)
      simpa using hs) (by norm_num))
    (mul_le_mul_of_nonneg_left hw (by norm_num))

end Rank2.Internal.BoolMM
