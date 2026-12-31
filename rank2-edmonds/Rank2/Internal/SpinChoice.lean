import Rank2.Internal.SpinPair

/-! Test all constant-size candidates on a small chart. The search
does not evaluate any field extension coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Frag
variable {K : Type} [Field K] [DecidableEq K] {m : ℕ} {s : Fin 6 → Fin m}
    {a : Left m K} {C : Mid m K} {b : Right m K}
    {z : Fin 23 → K} {u v : K} {M : Surface m K} {i j : Fin m}

abbrev Compact := Both (Point 23) (Face 8)
abbrev Trial := Fin 23 × Option (Fin 23)

def unitValue {A : Wire} : PowerF A → Code A Scalar
  | .variableX => .lit true
  | .fixed p => p
  | .add p q => .add (unitValue p) (unitValue q)
  | .sub p q => .sub (unitValue p) (unitValue q)
  | .mul p q => .mul (unitValue p) (unitValue q)

theorem unitValue_ok {A : Wire} (f : PowerF A) (x : A K) :
    val (unitValue f) x = f.atValue x 1 := by
  induction f <;> simp [*,unitValue]

def candidate (e : Trial) : Code Compact Move :=
  .pair (.atIdx .fst e.1) (e.2.elim (.lit false) (fun j => .atIdx .fst j))

def valid : Code Payload Flag :=
  both (opposite (.isZero (unitValue first.base)))
    (both (opposite (.isZero (unitValue second.base))) (opposite (.isZero (unitValue second.cross))))

def test (e : Trial) : Code Compact Flag :=
  .seq (.pair (candidate e) .snd) valid

def select : Code Compact Move :=
  seek test candidate (.pair (.lit false) (.lit false))

theorem candidate_ok (e : Trial) (z : Fin 23 → K) (Y : Surface 8 K) :
    val (candidate e) (z,Y) = (z e.1,e.2.elim 0 z) := by
  rcases e with ⟨i,_ | j⟩ <;> rfl

theorem valid_iff (M : Surface m K) (s : Fin 6 → Fin m) (u v : K) (i j : Fin m) :
    val valid (carry M s u v i j) = true ↔ Direction M s u v := by
  rw [direction_iff _ _ _ _ i j]
  rw [valid,val_both,val_both,val_opposite,val_opposite,val_opposite,
    val_isZero,val_isZero,val_isZero,unitValue_ok,unitValue_ok,unitValue_ok,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]

theorem test_iff (e : Trial) (z : Fin 23 → K) (M : Surface m K) (s : Fin 6 → Fin m)
    (i j : Fin m) : val (test e) (z,M.part (eight s i j)) = true ↔
      Direction M s (z e.1) (e.2.elim 0 z) := by
  rw [test,val_seq,val_pair,candidate_ok,val_snd]
  exact valid_iff M s _ _ i j

theorem select_ok (h : Expose.Minor a C b (s 0) (s 1) (s 2) (s 3) (s 4) (s 5))
    (hz : Function.Injective z) (i j : Fin m) :
    let M := Surface.initial a C b
    let y := val select (z,M.part (eight s i j))
    Direction M s y.1 y.2 := by
  let M := Surface.initial a C b
  have he : ∃ e, val (test e) (z,M.part (eight s i j)) = true := by
    obtain ⟨l,r,hd⟩ := choose_direction h hz (by decide)
    exact ⟨(l,r),(test_iff _ z M s i j).mpr hd⟩
  obtain ⟨e,hh,hy⟩ := seek_hits he candidate (.pair (.lit false) (.lit false))
  dsimp only [select]
  rw [hy,candidate_ok]
  exact (test_iff _ z M s i j).mp hh

end Rank2.Internal.Sack.Spin
