import NR15.Flag.WarmCoupled
import NR15.Flag.WarmTag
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
    
variable {Z₂ Z₃ Z₄ : TagTree.Array} {entry : Note F}
    {A₁ : Chamber.Cell F N m}

/-- The previously verified entry of the retained prefix of a chain. -/
structure File (C : Relay.Solver F) (A : Matrix (Fin N) (Fin N) F)
    (r : Profile a x job f) (pay : Fin m → ℤ) (s : Fin N → ℤ)
    (V : Publication F N (Fin m)) (ξ : Mem ℕ)
    (code : Epoch.Codes) (t₀ : Fold.Slot x → ℕ) (pick : Fold.Slot x → Fin N)
    (E : Pullback F N) (Ψ : ℕ → Dual F (Fin N → F))
    (q₀ : Fold.Slot x) (d : Bool) (i : ℕ)
    (T₀ : Mem (Station.Node F N)) (D₀ : Mem (Station.Stroke F N))
    (P : Mix.Reg F N) (z₀ : Mem Card) (B Z Z₁ : TagTree.Array) (entry : Note F)
    (A₁ W₀ W₁ : Chamber.Cell F N m) : Prop where
  saved : Saved C A r pay s V ξ code t₀ pick E Ψ q₀ d W₀ W₁ (D₀ i) Z Z₁ entry
  near : Near x E A₁ W₀
  common : TagTree.Agrees Z B W₀.limit
  later : TagTree.Agrees Z₁ B W₁.limit
  endAt : Chamber.Live x V s W₁
  dom : (T₀ i).chart.dom = (Chamber.node x E W₀).chart.dom
  incoming : Moor.incoming s (fun l => ξ l.val) T₀ D₀ i (i+1) ≤ P
  receipts : d = false → ∀ h, rank r.sound h < rank r.sound q₀ →
    inventory entry h.val = z₀ h.val

include v in
theorem Position.file (f : i < n) (k : Beat r₁'.sound q q₀ d i)
    (fresh : TagTree.Agrees B Z₂ (X₀ (i+1)).limit) :
    ∃ W₀ Z₃ Z₄,
      File C A r₁' pay s V ξ code t₀ pick E Ψ q₀ d i T₀ D₀ (B' i) z₀ Z₂ Z₃ Z₄
        (note w₀.2 i) (X₀ i) W₀ (X₀ (i+1)) := by
  obtain ⟨W₀,Z₃,Z₄,e,eq,main,_,late⟩ := v.log.saved i f q₀ d k
  have g := late.trans fresh le_rfl
  obtain ⟨_,t⟩ := e.result
  refine ⟨W₀,Z₃,Z₄,e,near_given eq main,e.kept.trans g e.low,g,t.ready,?_,
    v.course.arrivals i f,?_⟩
  · rw [v.past i f.le]
    exact main.dom
  intro h l b
  subst d
  exact v.ledgers i f q₀ k l (b.trans_eq k.sub.2.1.symm)

variable (past : File C A r₁' pay s V ξ code t₀ pick E Ψ q₀ false i
    T₀ D₀ P z₀ B Z₃ Z₄ entry A₁ W₀ W₁)
include past
theorem File.dark :
    Black r₁' q₀ A pay s V C (Sail.heading code r₁'.sound t₀ pick q₀) Z₃
      (inventory entry) W₀ W₁ entry.1.2 E (D₀ i) ∧
    TagTree.Agrees entry.1.2.2.2.2.2 B W₁.limit ∧ W₀.pivot = pick q₀ := by
  have m := past.saved.issued
  unfold stored at m
  simp only [Bool.false_eq_true,ite_false] at m
  exact ⟨m.1,m.2.2.1.symm ▸ past.later,past.saved.tip⟩

end NR15.Flag.Aux.Vessel
