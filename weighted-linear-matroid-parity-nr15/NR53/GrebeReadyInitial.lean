import NR53.GrebeReadySaved
import NR53.OrioleOriginStart

/-! The same ordinary source supplies the unmodified singleton addresses and the equality entrance after replacing all virtual leaves. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Recover
open Phys.Reader Ordinary Recovery.Extract Substitute.Pool Packing Rack
open Phys.Bands.Level Tables
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] [Fintype U]
  {n m r t e d H r₀ N : ℕ} {i j k : Fin n}
  {s : Fin n → ℤ} {C : Matrix (Fin n) (Fin n) F} {V₀ : Fin n → Fin n → F}
  {D₀ : Family F (Fin n) U} {R : Hubs D₀ G} {S₀ : Set G}
  {y₀ y₁ : Tableau F} {l : Answer} {b : Addr} {c : Stock F}
  {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n}
  {A₂ : Mat F r m} {cost : Fin m → ℤ} {D₂ : Prices r e}
  {z₀ : Depot F} {P₀ : G → FamilyOut F (Fin n)}
  {g₁ : ↥(chosen r l.2) → Fin n}
  {τ : Reprice.Task (Ordinary.Name m (chosen r l.2)) n}
  {q : Selection r} {τ₁ : Reprice.Task (Ordinary.Name m q) n}
  {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}

variable {x y old : Cabinet F} {e₀ : ↥(chosen r l.2) → Fin n}
  {D h₀ : ℕ} {ρ : Fin n → ℕ} {opt : ℕ × ℕ × Bool}
  {root : Fin n → Fin n} {u₀ : Mem ℕ}

namespace Projection

theorem change_piles (a : Tables)
    (v : Stock.Entrance (startHubs R x.1.1) x g₀ q₀ r l e₀ b.2.2 opt) :
    Stock.Entrance (startHubs R x.1.1) (trimmed n a x) g₀ q₀ r l e₀ b.2.2 opt :=
  ⟨v.display,v.thin,v.tips,v.gates,v.cover,v.sides,v.saved,v.pos,v.cap⟩

set_option maxHeartbeats 680000 in
theorem initial
    (src : Source A₂ cost (chosen m l.1) (chosen r l.2) τ C s z₀)
    (a₁ : Branched.Chart A₂ cost (chosen m l.1) (chosen r l.2) D₂ z₀ R P₀ g₀ q₀ g₁)
    (good : Feasible A₂ cost D₂ (chosen m l.1) (chosen r l.2))
    (small : Branched.Light (chosen r l.2) z₀)
    (q : Verified (start z₀ 0) C (Recording.label τ) s)
    (h : 0 < H) (m₀ : Match n c (tables n z₀.1.1.1.1.2 D H (start z₀ 0)))
    (sync : InSync (layout τ) C s y₀)
    (v : Inverse (start z₀ 0) C (Recording.label τ) z₀.1.1.1.1.2 D H V₀)
    (names : Names (layout τ) b)
    (sums : ∀ i : Fin n, Pile.Sums i.val ((start z₀ 0).2 i.val))
    (enc : Flip.Encodes y₁.1
      (exposed C (Recording.label τ) (tables n z₀.1.1.1.1.2 D H (start z₀ 0)) V₀)
      (rowBits n z₀.1.1.1.1.2))
    (p : Stationed c b (ticket τ) D d h₀ 0 N ρ old
      (trimmed n (tables n z₀.1.1.1.1.2 D H (start z₀ 0)) (start z₀ 0)))
    (hi : (chosen r l.2).Nonempty) (lim : 5*z₀.1.1.1.1.2 ≤ opt.1^12)
    (f : 5*D+2 ≤ d) (max : m+n ≤ N) (room : 12*(n+1) ≤ N)
    (low : d ≤ 100*(N+1)) (cap : z₀.1.1.1.1.2 ≤ r₀) (high : r₀ ≤ N) :
    let x := start z₀ 0
    let y := trimmed n (tables n z₀.1.1.1.1.2 D H x) x
    Stock.Stage R y c (Bottom.shadesAt (layout τ) c y (Wedge.home R))
      b (Bottom.names y) (Bottom.readPin n y (Wedge.home R)) (Bottom.refresh (c.strip y) y₁)
      g₀ q₀ r l (fun i => q₀ (g₁ i)) opt h₀ N d ∧ Stock.Background n N d r₀ c y := by
  have z : z₀.1.1.1.1.2 ≤ n := a₁.stack.root.data.bound
  have side : Stock.columns n (start z₀ 0) = rowBits n z₀.1.1.1.1.2 :=
    Stock.columns_rows _ _
  obtain ⟨v,w⟩ := entry src a₁ q z rfl h m₀ sync v names sums (y₁:=y₁) (by rwa [side])
  exact ready p v names w (change_piles (b:=b) _ (enter_stock src a₁ good small names hi lim))
    (by omega) f max room low cap high

end Projection

end NR53.Branched.Rescan.Period
