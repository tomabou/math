import NR15.Flag.VesselPosition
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

variable {B' : Mem (Mix.Reg F N)} {shelf : Ramp.Rack.ListAt}

variable {cut : ℕ} {seed : Chamber.Cell F N m}
    {L₂ : Grid F}

variable (v : Position C A r₁' pay s V ξ code t₀ pick E Ψ q B'
      cut z₀ Z L₂ seed J l n T₀ D₀ X₀ H B L₀ w₀)
    (ahead : Ahead p q code.1 t₀ cut n)
    (piece : Printed C A r₁' pay s V ξ code t₀ pick E Ψ q₀ d W₀ W₁ D B n J l (D₀ (n-1)) (B' n) u)
    (prior : Chamber.face (X₀ n) = Chamber.face W₀)
    (small : (X₀ n).limit ≤ W₀.limit)
    (ρ : Ramp.Rota p q code.1 s ξ pick Q shelf B')
    (means : Chamber.Means δ p code.1 R h S L J l)
    (off : Outside p q₀ d ξ W₁ L₀ u.1.2)
    (retain : ∀ i < n, note u.2 i = note w₀.2 i)
    {w₂ : Cassette.Record F}

local notation "end₀" => (Ramp.refill p q (Prod.fst code) t₀ (n+1) E W₁)
local notation "A₁" => (store T₀ (n+1) end₀)
local notation "D₁" => (store D₀ n D)
local notation "X₁" => (store X₀ (n+1) W₁)
local notation "publish₀" => (Chamber.card ((a,(Fin.val q₀)),(Chamber.Cell.packet W₁)))
local notation "H₁" => (store H (Fin.val q₀) publish₀)
local notation "tag₁" => (Prod.fst (Prod.snd (Prod.fst (Prod.fst u))))
local notation "G₁" => (Prod.snd (Prod.fst u))


include v g piece prior small ρ means off retain
theorem move
    (jump : EqualIn (T₀ n) (Chamber.node x E W₀))
    (reading : d = false → inventory (note u.2 n) = H)
    (past : TagTree.Agrees B tag₁ cut)
    (data : Ramp.Recorded p q code.1 J l (n+1) s ξ B' A₁ D₁ w₂)
    (post : w₂.2 = u.2) :
    Position C A r₁' pay s V ξ code t₀ pick E Ψ q B' cut z₀ Z L₂ seed
      J l (n+1) A₁ D₁ X₁ H₁ tag₁ G₁ w₂ := by
  constructor
  · simp only [store,ite_true]
  · intro i h
    rcases h.lt_or_eq with h|rfl
    · simp only [store,ite_eq_right h.ne]
      exact v.past _ (Nat.le_of_lt_succ h)
    simp only [store,ite_true]
  · exact data
  · rw [post]
    exact append g v.log piece.written prior small retain (v.index ▸ jump)
  · intro e he
    have ne : e.val ≠ q₀.val := by
      intro t
      have eq : e = q₀ := Fin.ext t
      subst e
      exact he.ne g.sub.2.1.symm
    rw [store,ite_eq_right ne]
    exact v.remote e he
  · intro i h r hs t l
    rw [post]
    rcases (Nat.le_of_lt_succ h).lt_or_eq with a | rfl
    · rw [retain _ a]
      exact v.ledgers _ a _ hs _ l
    rw [reading (g.unique hs).2]
    exact v.remote t l
  · exact fun i w => (past i w).trans (v.former i w)
  · exact advance_trial g ρ means v.trial piece.result.active off
  · simp [store,v.seed]
  · intro h;omega
  intro _ a₁ b₁ b
  rw [Nat.add_sub_cancel] at b
  obtain ⟨rfl,rfl⟩ := g.unique b
  simp only [Nat.add_sub_cancel,store,ite_true]
  exact ⟨piece.result,trivial⟩

end NR15.Flag.Aux.Vessel

