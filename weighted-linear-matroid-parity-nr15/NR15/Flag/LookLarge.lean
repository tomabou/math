import NR15.Stairs.Rule
import NR15.Stairs.Birth
import NR15.Root.MdFolioQualify
import NR15.Blank.Depth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR53.Wedge.Recover NR53.Branched NR53.Branched.UpperFile
open NR15.Root NR15.Root.Cargo NR15.Flag.Lobby
variable [NeZero n] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {h : Pitch} {g f z y₀ : Part F n} {φ ψ : Fin n ≃ Fin n}
  {a b d : Fin n → Fin n → Prop}
  {P : Parent F I n k a} {Q : Parent F I n k b} {R : Parent F I n k d}

open NR15.Root.Mid NR15.Root.Pivot NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
variable {k₀ : ℕ} {O : Parent F J n k₀ a}
  {base : I → ℕ} {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
  {book₀ : Binder F} {D₀ : J → Act F n} {m : ℕ} {old hot cold : Part F n}


open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {M : Set (Fin n)} {δ : Fin n → Bool} {c₀ d₀ : Upper (Fin n)}
  {U : Finset ℕ} {Γ : Gauge} {T : Parent F (vertices U) n k a}
  {start : vertices U → ℕ}

theorem large_of_choice
    (q : Choice (Rule h i δ M) Γ 0 c₀ d₀ U)
    (hc : M = d₀.hidden) (hp : T.pieces = tree d₀ U) (ho : T.origin = d₀)
    (hb : cold.bits = δ)
    (st : Cargo.Reserve T start stub h.N h.H h.a h.b m cold active flags) :
    Large h i T cold := by
  intro j e
  have v : Rule h i δ M (T.pieces j).zone := by rw [hp];exact q.chosen j.property
  rw [hb]
  rcases v.2 with x|⟨l,k,t⟩
  · exact x
  rw [hc,← ho,← st.covers.hidden T.cover] at t
  exact (Set.disjoint_left.mp e k t).elim

end NR15.Stairs

