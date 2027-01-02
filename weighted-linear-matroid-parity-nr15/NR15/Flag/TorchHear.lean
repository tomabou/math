import NR15.Flag.TorchAudience
import NR15.Flag.TorchTrace
/-! An invariant for one named vector throughout the forward
sweep. Each listening row carries the linear form fixed at its owner. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Tier.Fold (Slot Core Body top bot hub)
variable {q q₀ q₁ q₂ : Slot x} {p₀ : Level.Sound N x}

variable {a r₀ : Slot x} {d e : Bool} {y : Fold.Book F × ℕ × Bool}

variable {Ψ : ℕ → Dual F (Fin N → F)} {G H : Grid F} {u₀ : Fin N → F}


def Actual (p : Level.Sound N x) (E : Pullback F N) (Ψ : ℕ → Dual F (Fin N → F)) :=
  ∀ (q : Slot x) (c : Bool) (v : Fin N → F),
    Ψ (code q.val c) (E (atDepth q c) v) = v (hub p q)

def Hears (p : Level.Sound N x) (Ψ : ℕ → Dual F (Fin N → F))
    (q : Slot x) (c : Bool) (G : Grid F) (i : ℕ) (v : Fin N → F) :=
  ∀ r d, needed p q c r d → G (code r.val d) i = Ψ (code r.val d) v

def Emits (p : Level.Sound N x) (Ψ : ℕ → Dual F (Fin N → F))
    (q : Slot x) (c : Bool) (G : Grid F) (i : ℕ) (v : Fin N → F) :=
  ∀ r d, future p q c r d → G (code r.val d) i = Ψ (code r.val d) v

theorem Hears.read (v : Hears p₀ Ψ q c G i u₀) : G (code q.val c) i = Ψ (code q.val c) u₀ :=
  v q c (own p₀ q c)
theorem Hears.emit (v : Hears p₀ Ψ q c G i u₀) : Emits p₀ Ψ q c G i u₀ :=
  fun _ _ h => v _ _ h.needed
theorem Emits.next (v : Emits p₀ Ψ q false G i u₀) : Hears p₀ Ψ q true G i u₀ :=
  fun _ _ h => v _ _ (after_now h)
theorem Emits.parent (v : Emits p₀ Ψ q c G i u₀) (h : Fold.Child p₀ a q) :
    Hears p₀ Ψ a d G i u₀ :=
  fun _ _ t => v _ _ (t.child h)

variable {P : Mix.Reg F N}
theorem Emits.listen (v : ∀ i u, P e i u → Emits p₀ Ψ q c G i u) :
    Mix.Listens P e Ψ (audience q c) G := by
  intro j y i u h
  obtain ⟨r,d,rfl,t⟩ := (member_iff p₀).mp y
  exact v _ _ h r d t

theorem Emits.of_listen (v : Mix.Listens P e Ψ (audience q c) G) (h : P e i u₀)
    (p : Level.Sound N x) : Emits p Ψ q c G i u₀ :=
  fun _ _ t => v _ (include_code t) _ _ h

open NR15.Root NR53.Branched.Rescan.Period
variable {K : Type} {τ : Reprice.Task K N} {f : Fin m → K}
    {A : Matrix (Fin N) (Fin N) F} {alt : Alt A}
    {pay : Fin m → ℤ} {Y : Publication F N (Fin m)}
    (w : Tide x A τ f pay s Y alt E 0) (broad : Bound.Broad N x)

include w
theorem exists_rows (p : Level.Sound N x) :
    ∃ Ψ, Actual p E Ψ := by
  have y (q : Slot x) (d : Bool) := w.dual (atDepth q d) (LinearMap.proj (hub p q) : Dual F (Fin N → F))
  choose φ m using y
  refine ⟨(fun k => if h : k < 2*(Level.directory x).1 then
    φ ⟨k/2,by omega⟩ (decide (k%2=1)) else 0),?_⟩
  intro q d v
  have h : code q.val d < 2*(Level.directory x).1 := by
    have : q.val < (Level.directory x).1 := q.isLt
    unfold code;split <;> omega
  have u : decide (code q.val d%2=1) = d := by cases d <;> simp [code]
  simp only [dite_eq_left h,u]
  have g : (⟨code q.val d/2,by omega⟩ : Slot x) = q :=
    Fin.ext (by change code q.val d / 2 = q.val;unfold code;split <;> omega)
  rw [g]
  exact m q d v

include broad
theorem raw_seed {B : Plan F} (b : Certified x s E p₀ B)
    (keys : Function.Injective (fun i : Fin N => ξ i.val))
    (a : Actual p₀ E Ψ) (h : i₀ ∈ region p₀ q c) :
    Hears p₀ Ψ q c (grid (B,ξ)) (ξ i₀.val) (axis F i₀) := by
  intro r d u
  rw [b.grid_at keys (u.dom h)]
  exact b.exact (a r d) w broad (u.dom h)

end NR15.Flag.Aux.Torch
