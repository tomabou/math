import NR53.TieLabStockTicketRun
import NR53.GrebeReportRelate

/-! Correct interpretation of the three tests if only membership on the fixed visible IDs is exposed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
section
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting
open Recovery.Extract NR53.Rack
variable {F : Type} [Field F] [DecidableEq F]
  {k u N r p h j : ℕ} {δ : ℝ} {z : Request F}
  {A : Mat F r p} {c : Fin p → ℤ} {X Y Z : Snapshot r p h}
  {b f : NR53.Counts} {x y : List (Request F)} {K : Selection p}
variable {t i j₀ L z₀ : ℕ} {d : Bool} {sig : Ticket}
  {l v : Answer} {a : Settings} {I₀ I₁ : Selection r} {J E Z₀ : Selection p}
  {D : Prices r h}

structure Gates (k u t : ℕ) (d : Bool) (j i L z : ℕ) (sig : Ticket) : Prop where
  move : sig.1 = true ↔ i < j
  watch : sig.2.1 = true ↔ i < j ∧ d = false ∧ u^5 ≤ t ∧ u^8 ≤ z
  retry : sig.2.2 = true ↔ i < j ∧ d = false ∧ u^5 ≤ t ∧ k*u^8 ≤ L ∧ 0 < i

theorem gates (k : ℕ) (a : Settings) (d : Bool) (l v : Answer) (L : ℕ) :
    Gates k a.2.1.1 a.2.1.2 d (chosen a.1.1 l.2).card (chosen a.1.1 v.2).card L
      (mismatch (chosen a.1.2 v.1) (marked a) (visible a)) (ticket k a d l v L) :=
  ⟨moving_iff,observe_iff,retry_iff⟩

/-! The observation surcharge is pinned to the comparison on the entry mask. -/
namespace Gates
variable (s : Gates k u t d j i L z₀ sig)

include s

end Gates

/-! When the retry bit is false, the returned tight support is maximum, even at an exact cutoff. -/
theorem stopped_at_cutoff (e : z.2 = (u,t,d)) (p : 0 < u) (a : stopAt k z ≠ z.1.r) :
    d = false ∧ u^5 ≤ t ∧ stopAt k z = k*u^8 := by
  have g := Nat.pow_le_pow_right p (by decide : 5 ≤ 8)
  simp only [stopAt,cut,e] at a ⊢
  split_ifs at a ⊢ <;> simp_all
  omega

theorem Gates.maximum
    (s : Gates k u t d I₀.card I₁.card (z.1.length (resolve k z)) z₀ sig)
    (e : z.2 = (u,t,d)) (p : 0 < u)
    (gain : I₁.card + 2*z.1.profit (resolve k z) = I₀.card)
    (out : Tight A c D J I₀ K I₁)
    (v : MaxTie A c D J I₀ K I₁ ∨ stopAt k z ≠ z.1.r ∧
      stopAt k z ≤ z.1.length (resolve k z) ∧ 0 < z.1.profit (resolve k z))
    (r : sig.2.2 = false) :
    MaxTie A c D J I₀ K I₁ := by
  rcases v with a | ⟨a,l,w⟩
  · exact a
  obtain ⟨d₀,act,b⟩ := stopped_at_cutoff e p a
  rw [b] at l
  by_cases pos : 0 < I₁.card
  · have v := s.retry.mpr ⟨by omega,d₀,act,l,pos⟩
    exact (Bool.false_ne_true (r.symm.trans v)).elim
  exact ⟨out,fun _ _ _ => by omega⟩

/-! One W.7 step, retaining the original basis in the idle case and the fixed IDs until the observation. -/
structure SearchStep (k u t : ℕ) (A : Mat F r p) (c : Fin p → ℤ) (D : Prices r h)
    (Z E J : Selection p) (S : Selection r) (K : Selection p) (T : Selection r)
    (z : Request F) (sig : Ticket) : Prop where
  same : z.2 = (u,t,false)
  start : z.1.s = S.card
  cap : S.card ≤ t
  rows : 0 < z.1.r
  finish : Interval.left k z = T.card
  out : Tight A c D J S K T
  idle : ¬T.card < S.card → K = J
  flags : Gates k u t false S.card T.card (z.1.length (invoke k z)) (mismatch K Z E) sig
  leg : u^5 ≤ t → Leg k u t A c D Z E J S K T z
  maximum : sig.2.2 = false → MaxTie A c D J S K T

theorem Gates.frozen (g : Gates k u t d j i L z₀ sig)
    (w : i < j → z₀ = j₀) : Gates k u t d j i L j₀ sig := by
  refine ⟨g.move,?_,g.retry⟩
  by_cases v : i < j
  · rw [← w v]
    exact g.watch
  simp [g.watch,v]

/-! Justify the saved set comparison and strict decrease for a retry. -/
namespace SearchStep
variable (v₀ : SearchStep k u t A c D Z₀ E J I₀ K I₁ z sig)

include v₀

theorem watched :
    sig.2.1 = true ↔ u^5 ≤ t ∧ u^8 ≤ mismatch K Z₀ E := by
  refine ⟨fun w => (v₀.flags.watch.mp w).2.2,fun ⟨a,b⟩ => v₀.flags.watch.mpr ⟨?_,rfl,a,b⟩⟩
  by_contra e
  rw [v₀.idle e] at b
  exact (not_le.mpr (v₀.leg a).small) b

theorem clean (a : u^5 ≤ t) (q : sig.2.1 = false) : mismatch K Z₀ E < u^8 :=
  not_le.mp fun h => Bool.false_ne_true (q.symm.trans (v₀.watched.mpr ⟨a,h⟩))

theorem next (x : sig.2.2 = true) :
    Leg k u t A c D Z₀ E J I₀ K I₁ z ∧ k*u^8 ≤ z.1.length (invoke k z) ∧
      0 < I₁.card ∧ I₁.card < I₀.card := by
  obtain ⟨d,_,a,c,b⟩ := v₀.flags.retry.mp x
  exact ⟨v₀.leg a,c,b,d⟩

end SearchStep

/-! All extra middle-band fees are attached to actual post-exchange observations. -/
section

def surcharge (sig : Ticket) : ℕ := if sig.2.1 then 1 else 0

namespace SearchStep
variable (v₀ : SearchStep k u t A c D Z₀ E J I₀ K I₁ z sig)
include v₀

end SearchStep

end

end

/-! Read the three decision bits on the actual endpoint or retain the previous basis on an idle step. -/
section
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {pile : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open NR53.Branched.UpperFile Ordinary Recovery.Extract Substitute.Pool
variable {u₀ : Mem ℕ} {y₀ : Tableau F} {r : ℕ} {l : Answer} {b : Addr}
  {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {k₀ : ℕ}
  {e₀ : ↥(chosen r l.2) → Fin n} {v : Recovery.Extract.Readout F} {o : NR53.Interval.Request F}
  {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}
open Packing
variable {opt : ℕ × ℕ × Bool} {machine : Stock.Engine F k₀ δ}
  {q : Selection r} {ℓ : Layout m q n} {T₁ : Set (Fin n)}
open NR53.Interval
variable {N₀ K₀ : ℕ} {E₀ E₁ Z : Selection m} {a₀ : Stock.Launch F}
open Rack
variable {B₀ : ℕ} {Ω : Form F (Fin n → F)}
variable {A₂ : Mat F r m} {cost : Fin m → ℤ} {D₂ : Prices r e}
variable {z₀ : Depot F} {P₀ : G → FamilyOut F (Fin n)}
  {g₁ : ↥(chosen r l.2) → Fin n}
  {τ : Reprice.Task (Ordinary.Name m (chosen r l.2)) n}
  {S₁ T₂ : Selection r} {J₁ J₂ : Selection m}
  {f₁ : ↥S₁ → Fin n} {d₁ : IndexStack F}
open scoped symmDiff
variable {r₀ : ℕ} {v' : Recovery.Extract.Readout F}
variable {J₀ V₀ V₁ : Selection m} {j₀ : ℕ}
variable {sig : Ticket} {d₀ : Restitch.Slim.Start F} {marks ids : Mem Bool}
namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)

section

include service₀

theorem gate_record
    (written : (chosen r v.2.2).card < (chosen r l.2).card →
      chosen m v.2.1 ∩ chosen m ids = J₂ ∩ chosen m ids) :
    let w := start c x₀ d r l b.2.2 opt
    let o := Packing.dispatch (order w)
    let a : Settings := ((r,m), (opt.1,opt.2.1),marks,ids)
    Gates k₀ opt.1 opt.2.1 opt.2.2 (chosen r l.2).card (chosen r v.2.2).card
      (o.1.length (resolve k₀ o)) (mismatch J₂ (chosen m marks) (chosen m ids))
      (ticket k₀ a opt.2.2 l v.2 (machine.distance w)) := by
  intro w o a
  have g := gates k₀ a opt.2.2 l v.2 (machine.distance w)
  rw [service₀.distance_eq] at g ⊢
  apply g.frozen
  intro e
  change mismatch (chosen m v.2.1) (chosen m marks) (chosen m ids) = _
  rw [mismatch,mismatch,written e]

end

/-! Combine the charged ordinary service, the true tight basis and the branch tests in one step. -/
section

include service₀

theorem record (b₀ : opt.2.2 = false)
    (eqv : Reflects (l:=l) R x₀ g₀ e₀ A₂ cost D₂ J₁)
    (cap : (chosen r l.2).card ≤ opt.2.1)
    (near : opt.1^5 ≤ opt.2.1 → mismatch J₁ Z E₀ < opt.1^8)
    (rad : opt.1^5 ≤ opt.2.1 → Radius A₂ cost D₂ J₁ (chosen r l.2)
      (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))).1 E₀ (opt.1^8))
    (out : Tight A₂ cost D₂ J₁ (chosen r l.2) J₂ (chosen r v.2.2))
    (idle : ¬(chosen r v.2.2).card < (chosen r l.2).card → J₂ = J₁)
    (bits : let o := Packing.dispatch (order (start c x₀ d r l b.2.2 opt))
      Gates k₀ opt.1 opt.2.1 opt.2.2 (chosen r l.2).card (chosen r v.2.2).card
        (o.1.length (resolve k₀ o)) (mismatch J₂ Z E₀) sig) :
    SearchStep k₀ opt.1 opt.2.1 A₂ cost D₂ Z E₀ J₁ (chosen r l.2) J₂ (chosen r v.2.2)
      (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))) sig := by
  let o := Packing.dispatch (order (start c x₀ d r l b.2.2 opt))
  have e : o.2 = (opt.1,opt.2.1,opt.2.2) := rfl
  have h := service₀.source
  have x := h.request.legal h.display.lit
  have p : 0 < opt.1 := pos_scale (x:=o) x.pos x.rows
  refine ⟨by rw [← b₀];exact e, h.request.units c d,cap,x.pos,service₀.remaining b₀,out,idle,?_,
    fun a => service₀.leg_at b₀ a cap (near a) (rad a) out,?_⟩
  · rw [← b₀,← (of_short (k:=k₀) (x:=o) b₀).1]
    exact bits
  exact bits.maximum e p service₀.profit out (service₀.best_for eqv out)

end

/-! The branch tests use the actual masks and the distance of the same ordinary execution. -/
section

include service₀

theorem logged (b₀ : opt.2.2 = false)
    (eqv : Reflects (l:=l) R x₀ g₀ e₀ A₂ cost D₂ J₁)
    (cap : (chosen r l.2).card ≤ opt.2.1)
    (near : opt.1^5 ≤ opt.2.1 → mismatch J₁ Z E₀ < opt.1^8)
    (rad : opt.1^5 ≤ opt.2.1 → Radius A₂ cost D₂ J₁ (chosen r l.2)
      (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))).1 E₀ (opt.1^8))
    (out : Tight A₂ cost D₂ J₁ (chosen r l.2) J₂ (chosen r v.2.2))
    (idle : ¬(chosen r v.2.2).card < (chosen r l.2).card → J₂ = J₁)
    (written : (chosen r v.2.2).card < (chosen r l.2).card →
      chosen m v.2.1 ∩ E₀ = J₂ ∩ E₀) (z : chosen m marks = Z) (t : chosen m ids = E₀) :
    let w := start c x₀ d r l b.2.2 opt
    let a : Settings := ((r,m), (opt.1,opt.2.1),marks,ids)
    SearchStep k₀ opt.1 opt.2.1 A₂ cost D₂ Z E₀ J₁ (chosen r l.2) J₂ (chosen r v.2.2)
      (Packing.dispatch (order w)) (ticket k₀ a opt.2.2 l v.2 (machine.distance w)) := by
  subst Z E₀
  exact service₀.record b₀ eqv cap near rad out idle (service₀.gate_record written)

end

end Served
end

end NR53.Branched.Rescan.Period.Stock
