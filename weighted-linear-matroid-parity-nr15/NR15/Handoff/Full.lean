import NR15.Handoff.Pass

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}

variable {χ : Fin n → Bool} {X : List (Fin n)} {κ : Spin.Archive F (Fin n)} {c : Deck F n}
  {σ : Fin n → ℤ} {L L' : List (Stroke F n)} {m₀ : Mem ℕ} {v : ℝ}

variable {Y : ℕ → Fin n → F} {Q b₀ : ℕ}
variable {s : Call F}
variable {a₀ : Grid F × Grid F} {b₁ b₂ : ℕ}


theorem both (q : Covered δ p χ b t H N h J Q G s C)
    (m : Marked C f) (g₀ : Stays C G) (y : Twin b n K a₀) :
    Twin b n (transport G K) (modify ((s,b,f),a₀)) ∧
      Done δ ((s,b,f),a₀) (allFee δ N H Q p C) := by
  have z₀ := q.shape.fee m
  obtain ⟨j₁,j₂⟩ := q.turn m g₀ (q.shape.few q.fits (l:=n) le_rfl)
    le_rfl ((Nat.le_add_right ..).trans z₀) y
  obtain ⟨l₁,l₂⟩ := q.turn m g₀ (q.shape.many q.fits le_rfl)
    q.shape.black ((Nat.le_add_left ..).trans z₀) j₁
  rw [flip_mul,transpose_transpose] at l₁
  unfold Done modify second first
  dsimp only
  rw [q.exactSize]
  exact ⟨l₁,j₂,l₂⟩

theorem pay_modify (d₀ : 0 < δ) (w : ι → Both F) (a : ∀ i, Done δ (w i) (T i)) :
    Paid F w (fun i => modify (w i)) T := by
  have x := Paid.input (F:=F) (a:=w) (T:=T)
  have y := x.fst.fst
  have h₁ := x.fst.snd.fst
  have h₂ := y.snd.fst.fst
  have e := (((y.pair (h₁.pair h₂)).pair x.fst.snd.snd).pair x.snd).seq
    (pay_turn d₀ _ fun i => (a i).1)
  exact (((y.pair (h₂.pair h₁)).pair x.fst.snd.snd).pair e).seq
    (pay_turn d₀ _ fun i => (a i).2)


end NR15.Handoff
