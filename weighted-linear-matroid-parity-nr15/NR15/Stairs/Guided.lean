import NR15.Stairs.Rule
import NR15.Stairs.Tower
import NR15.Root.MdPrepare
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

variable {deck deck' : Deck F} {m₀ : Maps}

open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {M : Set (Fin n)} {δ : Fin n → Bool} {c₀ d₀ : Upper (Fin n)}
  {U : Finset ℕ} {ρ : Fin n → Fin n} {μ : Replace.Packet F}

variable {M₀ t₀ : ℕ}

theorem recorded (v : Stowed g h.N h.H h.a h.b M₀) :
    NR15.Blank.Ok g.chart g.bits g.shape := by
  refine ⟨v.strong.ripe, v.ok.length, ⟨_,_,_,_,_,_,v.ok.tape,Branched.sign_odd _⟩,?_⟩
  intro k y
  obtain ⟨i,r,m⟩ := (v.cpt.live y).2
  exact ⟨i,r,by rw [← v.tint]; exact m⟩

theorem guided (v : Stowed g h.N h.H h.a h.b M₀)
    (q : Choice (Rule h i g.bits M) (h.height i,1) 0 g.shape d₀ U)
    (hi : i ≤ h.d) : FreshCut h i g :=
  fresh_of_choice q (recorded v) v.ok.tape.clean.build.separate hi rfl rfl rfl

theorem covered (v : Part.Prepared g h.N h.H h.a h.b M₀)
    (hi : i ≤ h.d)
    (p : i < h.d → Weave.Anchored h.N h.H (h.near (i+1)-2) g.shape g.owner g.bits)
    (q : i = h.d → ∀ j, j ∉ g.shape.hidden) :
    Deep (Rule h i g.bits g.shape.hidden) g.shape := by
  rcases hi.eq_or_lt with e|y
  · intro l α s
    have z := v.tray.leaves.deep v.ok.lasting v.ok.tape s
    obtain ⟨j,r,_⟩ := z.2
    exact (q e j (s.below r)).elim
  exact Rule.deep ((p y).deep v.ok.lasting v.ok.tape)

theorem Bare.clear {D : I → Act F n} (z : Bare P)
    (q : P.now g.shape g.owner g.fees (signs g.bits) book₀ m D) :
    ∀ j, j ∉ g.shape.hidden := by
  intro j t
  obtain ⟨i,_⟩ := (q.2.1.hidden _).mp t
  exact z.void i


end NR15.Stairs
