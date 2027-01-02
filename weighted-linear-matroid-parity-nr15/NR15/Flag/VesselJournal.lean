import NR15.Flag.VesselPrint
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

variable {x₀ : Task F} {v₀ : State F} {u : Gift F}
    {y z : ℝ}

variable {a : Fold.Panel F} {z₀ : Mem Card} {σ τ : Mem ℕ}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {code : Epoch.Codes} {P Q : Mix.Reg F N}
    {Y₀ : Fin N → Fin N → F} {b : ℕ} {G L₀ : Grid F}
    {st : Status F} {w₀ : Cassette.Record F}
    {B : TagTree.Array} {H : Mem Card}
    {Δ : ℤ} {j₀ : ℕ} {r₁ : Bundle.Packet}
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
variable {U : Type} {job : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {A : Matrix (Fin N) (Fin N) F} {V : Publication F N (Fin m)}
    {Z : TagTree.Array} {W : Fold.Slot x → ℕ}
    (r₀ : Profile a x job f)
    (stamp : ∀ q : Fold.Slot x, σ q.val = t₀ q)
    (focus : ∀ q : Fold.Slot x, τ q.val = (pick q).val)
    (g : Ridge.Beat p q q₀ d n)
open Ordered.Pale

variable {D : Station.Stroke F N} {W₀ W₁ : Chamber.Cell F N m}
    {Ψ : ℕ → Dual F (Fin N → F)} {page : Page F}
open Ridge NR53.Skew.Hubs NR53.Wedge

variable {w : Cassette.History F} {Z₁ : TagTree.Array}
    {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Station.Stroke F N}
    {Y : Station.Node F N}

variable {X₀ : Mem (Chamber.Cell F N m)}
    {r₁' : Profile a x job f}
    {w₁ : Cassette.History F}
    {tag : TagTree.Array}

structure Journal (C : Relay.Solver F)
    (A : Matrix (Fin N) (Fin N) F) (r : Profile a x job f) (pay : Fin m → ℤ)
    (s : Fin N → ℤ) (V : Publication F N (Fin m)) (ξ : Mem ℕ)
    (code : Epoch.Codes) (t₀ : Fold.Slot x → ℕ) (pick : Fold.Slot x → Fin N)
    (E : Pullback F N) (Ψ : ℕ → Dual F (Fin N → F))
    (q : Fold.Slot x) (n : ℕ) (D : Mem (Station.Stroke F N))
    (X : Mem (Chamber.Cell F N m)) (B : TagTree.Array) (w : Cassette.History F) : Prop where
  roof : n ≤ finish r.sound q
  rise : ∀ i ≤ n, (X i).limit ≤ (X n).limit
  saved : ∀ i < n, ∀ q₀ d, Beat r.sound q q₀ d i →
    ∃ W₀ Z Z₁,
      Saved C A r pay s V ξ code t₀ pick E Ψ q₀ d W₀ (X (i+1)) (D i) Z Z₁ (note w i) ∧
      Chamber.face (X i) = Chamber.face W₀ ∧
      EqualIn (Ramp.refill r.sound q code.1 t₀ i E (X i)) (Chamber.node x E W₀) ∧
      (X i).limit ≤ W₀.limit ∧
      TagTree.Agrees Z₁ B (X (i+1)).limit

variable (log₀ : Journal C A r₁' pay s V ξ code t₀ pick E Ψ q n D₀ X₀ B w)
    (written : Saved C A r₁' pay s V ξ code t₀ pick E Ψ q₀ d W₀ W₁ D B Z₁ (note w₁ n))
    (lost : Chamber.face (X₀ n) = Chamber.face W₀)
    (small : (X₀ n).limit ≤ W₀.limit)
    (kept : ∀ i < n, note w₁ i = note w i)

theorem unused :
    Journal C A r₁' pay s V ξ code t₀ pick E Ψ q 0 D₀ X₀ B w :=
  ⟨Nat.zero_le _,fun i h => by rw [Nat.eq_zero_of_le_zero h],fun i h => (Nat.not_lt_zero i h).elim⟩

include g log₀ written lost small kept
theorem append (e₀ : EqualIn (Ramp.refill p q code.1 t₀ n E (X₀ n)) (Chamber.node x E W₀)) :
    Journal C A r₁' pay s V ξ code t₀ pick E Ψ q (n+1)
      (store D₀ n D) (store X₀ (n+1) W₁) Z₁ w₁ := by
  constructor
  · exact g.bound
  · intro i h
    rcases h.lt_or_eq with a|rfl
    · have h := small.trans written.low
      simpa only [store,ite_true,ite_eq_right a.ne] using
        (log₀.rise i (Nat.le_of_lt_succ a)).trans h
    exact le_rfl
  intro i h u v g₁
  rcases (Nat.le_of_lt_succ h).lt_or_eq with a|rfl
  · obtain ⟨p₀,t,z,d₀,e,past,f,g₂⟩ := log₀.saved i a u v g₁
    have lt : i+1 ≠ n+1 := (Nat.succ_lt_succ a).ne
    have m := (log₀.rise (i+1) a).trans small
    rw [kept i a]
    simp only [store,ite_eq_right lt,ite_eq_right h.ne,ite_eq_right a.ne]
    exact ⟨p₀,t,z,d₀,e,past,f,fun b l => (written.kept b (l.trans_le m)).trans (g₂ b l)⟩
  have h₂ : q₀ = u ∧ d = v := g.unique g₁
  obtain ⟨rfl,rfl⟩ := h₂
  simp only [store,ite_true,ite_eq_right h.ne]
  exact ⟨W₀,B,Z₁,written,lost,e₀,small,fun _ _ => rfl⟩

end NR15.Flag.Aux.Vessel

