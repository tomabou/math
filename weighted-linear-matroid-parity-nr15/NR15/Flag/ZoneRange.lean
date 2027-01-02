import NR15.Flag.CanvasFit
/-! Birth numbers persist through retained slots. Each slot has two
private pins and room for a label per old physical axis. Names for
new flag arms fall in disjoint ranges indexed by the chain rank. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Zone
open NR53 NR15.Run Finset
open scoped Classical
variable {N t u k l i j n m b c r : ℕ}
  {F : Type} [Field F] [DecidableEq F]

def span (N : ℕ) := 8*(N+1)
def step (N : ℕ) := 2*N+1
def ticket (N t k : ℕ) := step N * t+k+1
def base (N t k : ℕ) := span N * ticket N t k
def endAt (N b : ℕ) := b+span N
def mark (N b : ℕ) := b+3*N
def start (N b : ℕ) := mark N b+2
def openAt (N b : ℕ) := start N b+N
def inside (N b i : ℕ) := start N b ≤ i ∧ i < endAt N b
def arms (N k : ℕ) : Set ℕ := {i | ∃ t, inside N (base N t k) i}

theorem lower (N t k : ℕ) : span N ≤ base N t k :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem ordered (w : ticket N t k < ticket N u l) :
    endAt N (base N t k) ≤ base N u l := by
  rw [base,base,endAt,← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ w

theorem serial (a : k < step N) (w : t < u) :
    ticket N t k < ticket N u l := by
  have z := Nat.mul_le_mul_left (step N) w
  rw [Nat.mul_succ] at z
  unfold ticket
  omega

theorem before (a : k < step N) (w : t < u) :
    endAt N (base N t k) ≤ base N u l := ordered (serial a w)

theorem unique (a : k < step N) (w : l < step N)
    (m : ticket N t k = ticket N u l) : t=u ∧ k=l := by
  have e : t=u := by
    rcases lt_trichotomy t u with p|p|p
    · exact ((serial a p (l:=l)).ne m).elim
    · exact p
    exact ((serial w p (l:=k)).ne m.symm).elim
  subst u
  unfold ticket at m
  exact ⟨rfl,by omega⟩

theorem apart (a : k < step N) (w : l < step N) (p : k ≠ l) :
    Disjoint (arms N k) (arms N l) := by
  refine Set.disjoint_left.mpr ?_
  rintro i ⟨t,h₀,h₁⟩ ⟨u,y₀,y₁⟩
  rcases lt_trichotomy (ticket N t k) (ticket N u l) with h|h|h
  · have e := ordered h
    unfold start mark at y₀
    omega
  · exact p (unique a w h).2
  have e := ordered h
  unfold start mark at h₀
  omega

theorem raw (w : i < span N) : i ∉ arms N k := by
  rintro ⟨t,h,_⟩
  have m := lower N t k
  unfold start mark at h
  omega

theorem safe (w : b = base N t l) (h : b ≤ i) (r : i < start N b) :
    i ∉ arms N k := by
  subst b
  rintro ⟨u,a,d⟩
  rcases lt_trichotomy (ticket N t l) (ticket N u k) with e|e|e
  · have q := ordered e
    unfold start mark at a r
    unfold endAt span at q
    omega
  · have z : base N t l = base N u k := congrArg (span N * ·) e
    rw [z] at r
    omega
  exact (lt_of_lt_of_le d (ordered e)).not_ge h

theorem pin (h : i < 2) :
    mark N (base N t l)+i ∉ arms N k :=
  safe (t:=t) (l:=l) rfl (by unfold mark;omega) (by unfold start;omega)

theorem listed (h : i < 3*N) :
    base N t l+i ∉ arms N k :=
  safe (t:=t) (l:=l) rfl (Nat.le_add_right _ _) (by unfold start mark;omega)

theorem duplicate (h : i < N) :
    start N (base N t k)+i ∈ arms N k := by
  exact ⟨t,Nat.le_add_right _ _,by unfold start mark endAt span;omega⟩

theorem reserve (h : openAt N (base N t k) ≤ i)
    (m : i < openAt N (base N t k)+2*N) : i ∈ arms N k :=
  ⟨t,(Nat.le_add_right _ _).trans h,by unfold openAt start mark at m; unfold endAt span;omega⟩

def physical (N i : ℕ) := 3*N+i
theorem physical_safe (h : i < N) : physical N i ∉ arms N k :=
  raw (by unfold physical span;omega)
theorem physical_injective (N : ℕ) : Function.Injective (physical N) :=
  fun _ _ h => Nat.add_left_cancel h

def Quiet (N i : ℕ) : Prop := i < span N ∨ ∃ k, i ∈ arms N k

theorem noise (w : b = base N t l) (h : b ≤ i) (r : i < start N b) :
    ¬Quiet N i := by
  rintro (e|⟨k,e⟩)
  · exact e.not_ge ((lower N t l).trans (w ▸ h))
  exact safe w h r e

theorem quiet (a : i ∈ arms N k) : Quiet N i := .inr ⟨k,a⟩

end NR15.Flag.Aux.Zone

