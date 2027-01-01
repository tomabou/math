import FastLDMI.Global.Cache.Update

/-! # Transferred arrears and finite complementary potential -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage Lineup
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

variable {stream : Feed.Stream (Plan V W K) W K}
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}
variable {R₃ : Register V W K} {F₃ : Matrix W V K}
variable {x₀ x₁ : Memory V W K}
    {q₁ : Device V W}
variable {f : Shift V W K}

theorem amortized (g : Driver q₀ solver β R N H)
    (s : Scene P T L N H) (t : Scene Q T' M N H)
    (a : Whole q₀.c.v q₀.c.γ q₀.c.d univ T S₁)
    (b : Whole q₀.c.v q₀.c.γ q₀.c.d univ T' S₂)
    (v : Covers q₀.c R₀ F₀ P T D)
    (e : Retained D univ T T' keep)
    (k : ∀ A, Windowed.Active keep A → board R₁ A = board R₀ A) (u : ℕ) :
    splitCost q₀ β R (H+N) u R₀ R₁ S₁ S₂ keep +
      unitRate q₀ β R*tally (debit q₀.c q₀.base R₀) S₁ ≤
    bill q₀ β R (H+N) u + unitRate q₀ β R*tally (debit q₀.c q₀.base R₁) S₂ +
      2*unitRate q₀ β R*Payout.allowance q₀.c q₀.base D.card (dropped D keep T) := by
  have y := Strip.conserved q₀.base q₀.c a b s.view t.view e k
  have i := Strip.total_debit keep (debit q₀.c q₀.base R₀) S₁
  have j := Strip.total_debit keep (debit q₀.c q₀.base R₁) S₂
  have h := Payout.cap a s.view ⟨g.ok.basis,s.good.1,s.good.2.1⟩ v q₀.base keep
  simp only [splitCost,bill,Lineup.cost,← i,← j,y]
  rw [mul_add (unitRate ..),mul_add (unitRate ..)]
  have m := Nat.mul_le_mul_left (unitRate q₀ β R) h
  rw [mul_assoc 2]
  omega

def reserve (q : Device V W) (β R H : ℕ) (x : Memory V W K) :=
  unitRate q β R * credit q H - unitRate q β R * amount q x

theorem Correct.balance (x : Correct q₀ P T x₀) (s : Scene P T L N H) (β R : ℕ) :
    reserve q₀ β R (H+N) x₀ + unitRate q₀ β R * amount q₀ x₀ =
      unitRate q₀ β R * credit q₀ (H+N) :=
  Nat.sub_add_cancel (Nat.mul_le_mul_left _ (x.bounded s))

theorem start_paid (g : Driver q₀ solver β R N H) (s : Scene P T L N H) :
    let y := start q₀ solver T P.mate P.mat
    Correct q₀ P T y.val ∧
      y.time + reserve q₀ β R (H+N) y.val ≤
        issue q₀ β R (H+N) + unitRate q₀ β R * credit q₀ (H+N) := by
  obtain ⟨x,h⟩ := start_ok g s
  exact ⟨x,by rw [← x.balance s];omega⟩

def Sufficient (q : Device V W) (P : Input V K) (T : Store V K) (D : Finset V) :=
  ∀ R₀ F₀, Mounted q.c R₀ F₀ univ T → Covers q.c R₀ F₀ P T D

def stipend (q : Device V W) (β R H u : ℕ) (D : Finset V)
    (T : Store V K) (keep : Mask V) :=
  bill q β R H u + 2*unitRate q β R*Payout.allowance q.c q.base D.card (dropped D keep T)

theorem revise_ok (g : Driver q₀ solver β R N H)
    (s : Scene P T L N H) (t : Scene Q T' M N H)
    (x : Correct q₀ P T x₀) (v : Sufficient q₀ P T D)
    (z : CorrectShift q₀ P Q D f u) :
    let y := revise q₀ solver T' P.mate Q.mate D f x₀
    Correct q₀ Q T' y.val ∧
      ∃ keep, Retained D univ T T' keep ∧
        y.time + reserve q₀ β R (H+N) y.val ≤
          reserve q₀ β R (H+N) x₀ + stipend q₀ β R (H+N) u D T keep := by
  have i := x.balance s β R
  obtain ⟨S₁,R₀,F₀,a,m,rfl⟩ := x
  generalize eq : staying q₀ D T' S₁ = keep
  obtain ⟨k,R₁,F₁,n,c,w,h⟩ := revise_run g s t a m z eq.symm rfl
  have b := program_ok (q₀:=q₀) g.ok.basis t.view
  have y := amortized g s t a b (v _ _ m) k c u
  have x' : Correct q₀ Q T' (image Q (program q₀ T') R₁ F₁) := ⟨_,_,_,b,n,rfl⟩
  have j := x'.balance t β R
  dsimp only
  rw [w]
  refine ⟨x',keep,k,?_⟩
  unfold stipend
  simp only [amount,image,Cot.display] at i j h ⊢
  omega

end
end FastLDMI.Global.Cache
