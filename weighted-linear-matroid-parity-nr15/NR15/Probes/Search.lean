import NR15.Probes.Dispatch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}
variable {opt : Option Test} {rep : ℕ → ℕ} {β : Bool}
variable {steps : ℕ → Level M} {cost : ℕ → Widths}


theorem finish_round {zEnd : Z} (h : Works sys₀ 1 chan z u.2.2.2)
    (b : 0 < B) (t : 0 ≤ ρ) (v : (B:ℝ)+B ≤ K)
    (x : Shows u.2.1 l) (y : ∀ m ∈ l, real m = true)
    (w : chan (z,false,u.2.2.2) l (zEnd,true,r) i)
    (e₀ : (l.length+i)*M.scale ≤ n) (c₀ : n+2 ≤ k) :
    executes sens core d slack (u,B,k) r (total (length u) n B M.scale K ρ) := by
  let m := n / M.scale
  have a : l.length+i ≤ m := (Nat.le_div_iff_mul_le M.valid).mpr e₀
  have e₁ : m ≤ (m/B+1)*B := by
    have w := Nat.div_add_mod m B
    have q := Nat.mod_lt m b
    rw [Nat.succ_mul,Nat.mul_comm (m/B)]
    omega
  have p : 0 ≤ K := le_trans (by positivity) v
  have u₁ : 0 ≤ finalFee (length u) (rounds n B M.scale) B K ρ := by
    unfold finalFee Run.Flow.reserve; positivity
  refine extend (n:=m/B+1+1)
    (finish h b t v x y w (a.trans e₁) ?_ ?_ ?_) ?_
  · exact (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ length u)).trans
      (le_add_of_nonneg_right u₁)
  · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right u₁)
  · exact le_add_of_nonneg_left (by positivity)
  have hm : m ≤ n := Nat.div_le_self .. 
  have hm₁ := Nat.div_le_self m B
  omega

def limitFuel (M : Model R V A) (u : Pack F X P) (xs : Schedule)
    (span : Widths) (cost : ℕ → Widths) :=
  capacity M (layers u) xs.length span (cost (layers u))

theorem search (c : Circuit sens core d slack u B K ρ M marks tips span steps cost)
    (v : (B:ℝ)+B ≤ K) (a : Table (steps (layers u)) G C vecs)
    (t : Trials R G C xs) (h : u.2.2.2 = original F marks)
    (s : Shows u.2.1 (tests (steps (layers u)) vecs xs))
    (cap : limitFuel M u xs span cost ≤ k) :
    ∃ q r H T opt, RunResult M G C xs q r H T opt u span cost ∧
      executes sens core d slack (u,B,k) r
        (total (length u) (endQuote M u xs span cost T) B M.scale K ρ) := by
  obtain ⟨p,w⟩ := c.stock.start
  have z₀ := c.run w
  rw [h] at z₀
  obtain ⟨Z,chan,z,l,z₁,r,i,q,H,T,opt,m,g,y₀,y₁,b,e₀,e₁⟩ := simulated c.stock w z₀ a t
  have r₁ : ∀ β, (T β).card ≤ (range M.tickets).card := by
    rw [e₀];exact ticket_max a H q
  refine ⟨q,r,H,T,opt,⟨b,(Nat.mul_le_mul_right _ y₁).trans e₁,r₁⟩,?_⟩
  rw [← h] at m y₀
  have y : ∀ m ∈ l, real m = true := fun m h₀ => tests_real _ (g.subset h₀)
  exact finish_round m c.width ((Nat.cast_nonneg _).trans c.drift) v
    (shows_prefix s g) y y₀ e₁ ((subset_max _ _ _ _ _ r₁).trans cap)

end Wire
end NR15.WP
