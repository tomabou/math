import NR15.Volume.Rate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Volume

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}
variable {K V J U : ℕ} {δ : ℝ}

variable {G : Matrix (Fin n) (Fin n) F} {z₀ z₁ : Glass F} {price : Mem ℤ}
  {A : Grid F} {Y : ℕ → Fin n → F}


/-- Panel, its computed surviving rows and the layer count, before choosing right hand sides. -/
structure Span (p : Scale) (a b : Deck F n) (χ : Fin n → Bool) (ρ : Fin n → ℤ)
    (L : List (Stroke F n)) (G : Matrix (Fin n) (Fin n) F)
    (z₀ z₁ : Glass F) (price : Mem ℤ) (t : ℕ) : Prop where
  actual : Journey a b L G
  before : Firm a χ
  after : Firm b χ
  lower : Reads a (width a b L) z₀
  upper : Reads b (future b L) z₁
  tag : ∀ i : Fin n, price i.val = ρ i
  bright : Bright b ρ χ (future b L)
  duration : L.length ≤ t
  size : mass p (live (future b L)) ≤ 2*p.2.2

structure End (κ : Archive F (Fin n)) (b c : Deck F n) (L : List (Stroke F n))
    (χ : Fin n → Bool) (ρ σ : Fin n → ℤ) : Prop where
  course : Course χ b c L ρ σ
  final : Firm c χ
  table : Whole κ c σ

structure Space (p : Scale) (χ : Fin n → Bool) (u l t H N h J : ℕ) : Prop where
  color : FitsRows χ u
  dark : 0 < u
  height : 0 < H
  room : t ≤ H
  wide : n ≤ N
  tall : H ≤ N
  right : l ≤ N
  square : min l u ≤ H*H
  fit : Fits p u l
  slab : N*H ≤ J*h
  cut : h ≤ p.2.2

variable (y₀ : Span p a b χ ρ L₁ G z₀ z₁ price t)
include y₀

theorem Span.scope : Scope p b χ (future b L₁) t := by
  have q := y₀.actual.trail
  refine ⟨y₀.after,by rw [eq_future q];exact q.rev.closed,?_,y₀.size⟩
  rw [eq_future q]
  exact fun i => (q.rev.bound i).trans (by simpa [Ridge.reverse] using y₀.duration)

theorem Span.obtain_pass (w₀ : End κ b c L₂ χ ρ σ) (X : List (Fin n))
    (s₀ : Space p χ u l t H N h J) :
    ∃ D, Rim.Passage p a b χ ρ L₁ G z₀ z₁ price u l t H N D ∧
      h*D ≤ allowance p h κ X a b c σ L₁ L₂ := by
  obtain ⟨D,k,m⟩ := choose_depth y₀.actual.trail w₀.course y₀.scope w₀.final
    w₀.final.sums w₀.table X (s₀.dark.trans_le s₀.color.1) s₀.cut
  refine ⟨D,⟨y₀.actual,y₀.before,y₀.after,y₀.lower,?_,y₀.tag,?_,y₀.duration,?_,?_,
    s₀.color,s₀.dark,s₀.height,s₀.room,s₀.square,s₀.right,s₀.color.1.trans s₀.wide⟩,m⟩
    <;> rw [← eq_future y₀.actual.trail]
  · exact y₀.upper
  · exact y₀.bright
  · exact y₀.size
  · exact k


end NR15.Volume
