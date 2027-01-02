import NR53.PinsContact
import NR53.PinsTwo
import NR53.RatioPhysical

/-! After selector removal the square has exactly one more row than the number of chosen parts. The endpoint pair cannot be consumed by an empty witness. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Pins
open Matrix Finset Force Skew Skew.Hubs Wedge Wedge.Recover Substitute Substitute.Pool
variable {F U H : Type} [Field F] {N : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {c : Channels F IDs V N} {x : Deck} {r : V → Fin N}
  {D : Grid F} {d z : Fin N → F} {L : Finset (Fin N)}
  {K : Matrix (Fin N) (Fin N) F}
  {Y : Family F (Fin N) U} {R : Hubs Y H} {T : Finset U}

theorem Two.width (a : Two x c r D K d z) :
    x.n true = Fintype.card V+1 ∧ x.n false = x.n true := by
  have q := a.named.square a.physical a.regular
  have b := Fintype.card_congr (a.named.combined q)
  simp only [Wedge.Recover.Gates,Fintype.card_sum,Fintype.card_fin,Fintype.card_option,
    Fintype.card_prod,Fintype.card_bool] at b
  exact ⟨by omega,q⟩

theorem FixedSet.width (a : FixedSet x c r L D K) :
    x.n true+x.n true = L.card + 2*Fintype.card V ∧ x.n false = x.n true := by
  have q := a.names.square (a.root_physical a.dim a.base) a.regular
  have b := Fintype.card_congr (a.names.combined q)
  simp only [Main,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,
    Fintype.card_prod,Fintype.card_bool] at b
  exact ⟨by omega,q⟩

theorem success_pos (q : R.success z T) : 0 < T.card := by
  classical
  let A := Y.B.submatrix (R.port T) (R.port T)
  let l := Y.c ∘ R.port T
  let y := Skew.cons 0 (z ∘ R.port T)
  have h : Regular (border (border A l) y) := q
  have w := (Cofactor.normalized ((Y.form.pull (R.port T)).border l) h).2
  by_contra! a
  have b : y = 0 := by
    ext i
    cases i with
    | none => rfl
    | some v => exact (not_lt.mpr a (card_pos.mpr ⟨_,v.1.property⟩)).elim
  rw [b,zero_dotProduct] at w
  exact zero_ne_one w

end NR53.Recovery.Pins
