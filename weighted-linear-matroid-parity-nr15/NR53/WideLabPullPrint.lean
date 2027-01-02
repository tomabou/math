import NR53.WideLabPullPost
import NR53.WideLabPullAll
import NR53.WideLabHandRates

/-! Charge the cumulative work of a vector of tests before the final disjoint factor. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}
variable {d : Desk F} {w₀ : J → Desk F}
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}
open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}
variable {y₀ : Flank F} {u₀ : Refinement F} {Y₁ : J → Flank F}
  {a₀ : J → Refinement F} {δ : ℝ}
namespace Pull
variable {b₁ : ℕ} {rows : Grid F} {r₁ : Dual F (Fin (span n) → F)}
  {f₁ : Dual F (Fin m → F)} {u₁ : Shift F}
open Replace Replace.Passage
variable {E : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)} {u₂ : Factors F}
  {mp : Hand.Mix F} {a₃ : Ids}
open Branched.Rescan.Period.Hidden
variable {W₀ : Fin n → Fin n → F} {R₁ : Reduce.Peel.State F} {η N : ℕ}
  {a₄ : Tables} {board₀ : Flip.Board F} {X₁ : Type} [Fintype X₁]
  {τ₁ : Reprice.Task X₁ n}

theorem paid_before (a : J → PileRows F) (h : 0 < δ) (b : Budget T)
    (w : ∀ i, ArrayCost (a i).2.1 (span (a i).1.width) (T i))
    (l : ∀ i, (lineUp (a i).1 (a i).2.1 (a i).2.2).bills δ ≤ T i) :
    Paid F a (fun i => before (a i).1 (a i).2.1 (a i).2.2) T := by
  have v := Paid.input (F:=F) (a:=a) (T:=T)
  have y := (v.fst.pair (v.snd.fst.pair (paid_gather _ b w))).seq (paid_slide true _ b w)
  have f := (fixed_blank Fixed.left).paid a b (F:=F)
  have z : Paid F a (fun i => lineUp (a i).1 (a i).2.1 (a i).2.2) T :=
    ((v.fst.pair f).pair (v.snd.fst.pair ((Fixed.num 0).empty.paid a b))).pair y
  exact (v.fst.pair (v.snd.fst.pair (z.seq (paid_post _ h b l w)))).seq
    (paid_slide false _ b w)

abbrev ActRows (F : Type) := Hand.Print F × PileRows F
def reply (x : ActRows F) := act x.2.1 x.1 x.2.2.1 x.2.2.2
def job (x : ActRows F) := tryRows x.1 x.2.2.1

structure Fits (x : ActRows F) (δ t : ℝ) : Prop where
  one : 1 ≤ t
  size : ArrayCost x.2.2.1 (span x.2.1.width) t
  lastSize : ArrayCost x.2.2.1 x.1.1.2.1 t
  disjoint : (lineUp x.2.1 x.2.2.1 x.2.2.2).bills δ ≤ t
  pos : 0 < Passage.size (job x)
  labor : Passage.labor δ (job x) ≤ t

/-! Execution with the same precomputed factors as the updated board. -/
theorem paid_reply (a : J → ActRows F) (e : 0 < δ)
    (w : ∀ i, Fits (a i) δ (T i)) :
    Paid F a (fun i => reply (a i)) T := by
  have b : Budget T := fun i => (w i).one
  have y := Paid.input (F:=F) (a:=a) (T:=T)
  have r := y.snd.seq (paid_before _ e b (fun i => (w i).size) (fun i => (w i).disjoint))
  exact (y.fst.pair (y.snd.snd.fst.pair r)).seq (paid_last _ e b
    (fun i => (w i).lastSize) (fun i => (w i).pos) (fun i => (w i).labor))

def complete (n r : ℕ) (x : Cabinet F) (a : Tables) (d : Desk F) (b : ℕ) (g : Grid F) : ActRows F :=
  (Hand.setup (drafted n r (raw n x a) d),d,b,g)

def price (δ : ℝ) (n η : ℕ) := 4*headCost δ n (512*η^12)

theorem raised_cost {b a : ℕ} {t : ℝ} (v : ArrayCost b a t) :
    ArrayCost b a (4*t) := by
  obtain ⟨u,y,w⟩ := v
  have p : t ≤ 4*t := by linarith [Nat.cast_nonneg (α:=ℝ) b]
  exact ⟨u.trans p,y.trans p,w.trans p⟩

/-! Physical tests with up to 256 times the rank-scale parameter remain within one matrix-product bound. -/
theorem funded (h : Closing d e B D k σ H) (t : CutList l₀)
    (v : Hidden.Ticket n r η N x a₄ board₀)
    (c : k+1 ≤ 64*η^12) (u : b₁ ≤ 256*η^12) (p : 0 < δ) :
    Fits (complete n r x a₄ d b₁ rows) δ (price δ n η) := by
  let y := images n r (raw n x a₄)
  let w := complete n r x a₄ d b₁ rows
  have ty := (h.front t).size
  have z : w.1.1.2.1 = span n := ty
  have q : y.1 ≤ 4*r+2 := images_le v.room.setup v.room.rows
  have f := Replace.span_bound y.1
  have e := v.room.rank
  have g : 0 < η^12 := pow_pos v.positive _
  have l : 0 < Replace.spanSize y.1 := (Nat.zero_le _).trans_lt (Replace.span_lt _)
  have r₁ : b₁+1 ≤ 512*η^12 := by omega
  have b : Passage.size (job w) = Replace.spanSize y.1+b₁ := rfl
  have a : Passage.size (job w) ≤ 512*η^12 := by omega
  have j : Passage.width (job w) ≤ span n+512*η^12 := by
    change w.1.1.2.1 + Passage.size (job w) ≤ _
    rw [z]
    omega
  have one := headCost_one (n:=n) p (show 0 < 512*η^12 by omega)
  refine ⟨by unfold price;linarith,raised_cost (flank_size r₁ p (congrArg span h.width) rfl),
    raised_cost (flank_size r₁ p z rfl),?_,?_,?_⟩
  · exact (Refinement.total_cost (u₀ := lineUp d b₁ rows) h.stored
      (by omega : k+1 ≤ 512*η^12) (by change b₁ ≤ _;omega) p).trans (tile_limit ..)
  · change 0 < Passage.size (job w)
    omega
  exact ((WideChoice.increase (by linarith : 2 ≤ 9/4+δ) a j).trans
    (WideChoice.use_plain ..)).trans (show headCost δ n (512*η^12) ≤ _ by unfold price;linarith)

/-! Convert the charge to the period rate. -/
section
open Repair.Actual
variable {n₀ r₂ η₀ N₀ m₃ : J → ℕ} {u₄ : J → Tables}
  {x₂ : J → Cabinet F} {b₂ : J → Flip.Board F} {d₂' : J → Desk F}
  {g₀ : J → Grid F}

theorem bill (u : 0 < δ) (t : δ ≤ 1/2)
    (q : Hidden.Ticket n r η N x a₄ board₀) :
    price δ n η ≤ 2000000000 * entryFee δ η N 15 := by
  have p := q.positive
  have w := q.room.width
  have z := q.broad
  have a : span n + 512*η^12 ≤ 1112 * N := by unfold span;omega
  have b : (512:ℝ)^(9/4+δ-1) ≤ 512^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num;linarith)
  have l : 1 ≤ (logFactor (200*N):ℝ)^2 := by
    exact one_le_pow₀ (by exact_mod_cast logFactor_pos (200*N))
  unfold price
  suffices y : headCost δ n (512*η^12) ≤ 500000000 * entryFee δ η N 15 by linarith
  rw [← plain_rate _ p,headCost,wideTime,wideTime,
    Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
  calc
    _ ≤ (512^2 * ((η^12:ℕ):ℝ)^(9/4+δ-1)) * (1112*(N:ℝ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right b (by positivity))
        (by exact_mod_cast a) (by positivity) (by positivity)
    _ = 291504128 * ((((η^12:ℕ):ℝ)^(9/4+δ-1)) * N) := by ring
    _ ≤ _ := mul_le_mul (by norm_num) (le_mul_of_one_le_right (by positivity) l)
      (by positivity) (by norm_num)

/-! Reuse the paid formation of the cut factors. -/
theorem paid_print (e : 0 < δ) (t : δ ≤ 1/2)
    (q : ∀ i, Invoice (n₀ i) (r₂ i) (η₀ i) (N₀ i) (x₂ i) (u₄ i) (b₂ i) (d₂' i) δ) :
    Paid F (fun i => ((Uncut.thin (x₂ i),u₄ i,b₂ i),d₂' i))
      (fun i => Hand.setup (drafted (n₀ i) (r₂ i) (raw (n₀ i) (x₂ i) (u₄ i)) (d₂' i)))
      (fun i => entryFee δ (η₀ i) (N₀ i) 15) := by
  let I := fun i => ((Uncut.thin (x₂ i),u₄ i,b₂ i),d₂' i)
  let Λ := fun i => entryFee δ (η₀ i) (N₀ i) 15
  let a := Paid.input (F:=F) (a:=I) (T:=Λ)
  have b : ∀ i, headRate δ (n₀ i) (η₀ i) ≤ (10000000:ℕ)*Λ i := by
    intro i
    rw [Nat.cast_ofNat]
    exact bound_head e t (q i).ticket
  have m := a.fst.seq ((paid_extracts e (fun i => (q i).ticket)).grow
    (U:=Λ) 10000000000000000 (fun i => by
      rw [Nat.cast_ofNat]
      exact bound_hidden e t (q i).ticket.positive))
  have n : Paid F I n₀ Λ := a.fst.fst.fst.fst.fst.fst.fst.fst.congr
    (fun i => congrArg Prod.fst (q i).ticket.length)
  have u := a.snd.seq ((paid_front d₂' e (fun i => (q i).front)).grow 10000000 b)
  let c := fun i => drafted (n₀ i) (r₂ i) (raw (n₀ i) (x₂ i) (u₄ i)) (d₂' i)
  have y : Paid F I c Λ := (n.pair m.fst).pair (m.snd.pair u)
  exact y.seq ((Hand.paid_setup c (fun i => (q i).hand)).grow 10000000 b)

end

end Pull
end Ledger

end NR53.Wedge.Spin.Deferred
