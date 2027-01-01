import FastLDMI.Tier.Balance.Cost

/-! # Running the bottom patches, preserving all original reading rows -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Balance
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}


variable {r₀ r₁ : Moment V} {c₀ c₁ : Cut V} {T : Agenda V} {H : Sequence ξ s T} 
variable {d₀ d₁ : Groups V}

variable {p₀ : V → Option (Cut V)} {u d₂ : V → V}


open Pulse

structure Product (V K : Type) where
  low : Store V K
  full : Matrix V V K
  reads : Matrix V V K
  history : Agenda V

abbrev Issue (V K : Type) := ℕ → Bin V K → Store V K → (V → V) → Pulse (Product V K)


variable {R₀ γ : ℕ} {patch : FastLDMI.Small.Patch V (V ⊕ V) K}
  {rows : Axis (V ⊕ V)} {shop : Issue V K} {z₀ : Product V K}


def product (ξ : Base V K) (T : Agenda V) : Product V K :=
  ⟨ξ.low,ξ.full,ξ.reads,T⟩

def Issued (m s R₀ n : ℕ) (P Q : Book V K) (Y : Bin V K) (x : Store V K)
    (L : Polar.Change V K) (D J : Finset V) (z : Product V K) :=
  ∃ (ξ : Base V K) (T : Agenda V), ξ.P = P ∧ ξ.Q = Q ∧ ξ.bank = Y ∧ z = product ξ T ∧
    Nonempty (Sequence ξ s T) ∧ T.choices.length ≤ 3*n ∧
    Original ξ x L ∧ Budgeted ξ s ∧
    Tiny.Roots m ((↑(R₀*s):ℤ)-s) ξ.P ξ.Q ξ.bank ξ.low ξ.L D J

def issueFee (a n R₀ s : ℕ) := a*(n+1)^2*Numeric.Dispatch.root (R₀*s)

def Issues (shop : Issue V K) (m s R₀ n a : ℕ) :=
  ∀ {P Q Y x L D J}, Tiny.Quote m s R₀ P Q Y x L D J →
    (shop s Y x P.mate).Ensures (Issued m s R₀ n P Q Y x L D J) (issueFee a n R₀ s)

theorem weaken (d : Tiny.Roots m δ P Q Y x L D J) (a : l ≤ δ) :
    Tiny.Roots m l P Q Y x L D J :=
  {d with clear := fun i r => (d.clear i r).mono a}

def duplicate (v : Axis V) (X : Matrix V V K) := Pulse.fill v v (Pulse.cell X)

theorem duplicate_val (v : Axis V) (X : Matrix V V K) : (duplicate v X).val = X := rfl

theorem duplicate_time (v : Axis V) (X : Matrix V V K) :
    (duplicate v X).time ≤ 6+v.len*(8+v.len*11) :=
  fill_time v v (n:=7) (fun _ _ => le_rfl)

variable [DecidableEq K]

def run (alg : Algorithm V K) (patch : FastLDMI.Small.Patch V (V ⊕ V) K)
    (v : Axis V) (rows : Axis (V ⊕ V)) (s : ℕ) (Y : Bin V K)
    (D J : Finset V) (σ : V → V) (p q : V → ℤ) (z : Product V K) := do
  let x ← ref z.low
  let X ← ref z.full
  let F ← ref z.reads
  let T ← ref z.history
  let g ← ref x.m
  let owner ← ref Y.owner
  let B ← duplicate v F
  let w ← Tiny.sweep patch v rows x D J σ p q X B
  restore alg v σ owner g T F s w

def runFee (n m κ γ s d : ℕ) := 20+n*(8+n*11)+Tiny.cap γ n m d+fee n κ s

theorem run_ok (svc : Gliding.Weak.Service n κ alg) (localSvc : FastLDMI.Small.Service n m 4 γ patch)
    (v : Axis V) (rows : Axis (V ⊕ V)) (v₀ : v.len ≤ n) (m₀ : m^2 ≤ 4*n)
    (r₁ : 100*(depth n+1) ≤ R₀) (s₀ : 10*s ≤ n) (room : Tiny.seats P.mate)
    (q : Issued m s R₀ n P Q Y x L D J z₀) :
    (run alg patch v rows s Y D J P.mate P.pay Q.pay z₀).Ensures
      (fun y => ∃ M A, Tiny.Transition m s Q Y x y L M A) (runFee n m κ γ s D.card) := by
  obtain ⟨ξ,T,rfl,rfl,rfl,rfl,⟨H⟩,a,o,r,t⟩ := q
  have z : rows.len ≤ 3*n := by rw [rows.length_eq,Fintype.card_sum,← v.length_eq];omega
  have p : Parameters H v n := ⟨v₀,a,s₀,room,r⟩
  have d : Tiny.Valid patch γ n m v rows ((s:ℤ)+debit (depth v.len) s)
      ξ.P ξ.Q ξ.bank ξ.low ξ.L D J ξ.full :=
    ⟨localSvc,v₀,z,m₀,weaken t (reserve v₀ r₁),ξ.alt,ξ.between⟩
  have c : 2+(2+(2+(2+(2+(2+(6+v.len*(8+v.len*11)+1+
      (Tiny.cap γ n m D.card+1+fee n κ s))))))) ≤ runFee n m κ γ s D.card := by
    unfold runFee; linarith [Nat.mul_le_mul v₀ v₀]
  unfold run
  refine Ensures.mono ?_ c
  refine Pulse.local_read (Pulse.local_read (Pulse.local_read ?_))
  refine Pulse.local_read (Pulse.local_read (Pulse.local_read ?_))
  refine Pulse.fixed (duplicate_val ..) (duplicate_time ..) ?_
  refine (d.execute ξ.reads).then_do ?_
  intro w y
  exact restore_ok svc p o y
end
end FastLDMI.Tier.Balance
