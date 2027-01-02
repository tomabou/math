import NR53.GrebePriceCuts
import NR53.OrioleRootExterior
import NR53.InitLabPeriodOpenStation
import NR53.OrioleFreightStack

/-! A positive height excludes protected singletons. Both legs of every remaining old label have the prescribed even sum. -/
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

namespace Projection

section

theorem label_fixed (τ : Reprice.Task (Ordinary.Name m q) n) (i : Fin n) :
    Recording.label τ (Recording.label τ i) = Recording.label τ i := by
  simp [Recording.label]

theorem leg_label (τ : Reprice.Task (Ordinary.Name m q) n) (i : Fin m) :
    Recording.label τ ((layout τ).leg (i,false)) =
    Recording.label τ ((layout τ).leg (i,true)) :=
  Recording.label_pair _ _

variable (src : Source A₂ cost (chosen m l.1) (chosen r l.2) τ C s z₀)
  (a₁ : Branched.Chart A₂ cost (chosen m l.1) (chosen r l.2) D₂ z₀ R P₀ g₀ q₀ g₁)
include src a₁

theorem paired : EvenPairs (start z₀ 0) (Recording.label τ) := by
  intro i z k h
  have l : i ∈ Stock.scope R (others R g₀) :=
    Classical.byContradiction fun no => z.ne' (Bottom.still a₁ src i no)
  obtain ⟨j,p⟩ := src.real_leaf a₁ i l
  have w : τ.name k = Sum.inl j := by
    have v := congrArg τ.name h.symm
    simpa [Recording.label,p] using v
  have y := src.filed.trace.fee (.inl j) (mem_image_of_mem Sum.inl (mem_univ _))
  have a := τ.even (.inl j)
  rcases τ.pairs i p with t|t <;> rcases τ.pairs k w with u|u <;> rw [t,u] <;> omega

theorem away (q : Verified (start z₀ 0) C (Recording.label τ) s)
    (z : r₀ ≤ n) (m₀ : Match n c (tables n r₀ d H (start z₀ 0)))
    (i : Fin n) (h : i ∉ Stock.scope R (others R g₀)) : c.virtual i.val ≠ true ∧
    (piles n (trimmed n (tables n r₀ d H (start z₀ 0)) (start z₀ 0)) i).2.1 = 0 := by
  have flat := Bottom.still a₁ src i h
  have a : inVirtual (tables n r₀ d H (start z₀ 0)) i.val ≠ true := by
    intro v
    obtain ⟨j,e,b,w⟩ := (in_virtual q z).mp v
    exact (Nat.zero_lt_of_lt (q.members b.1 w).1).ne' flat
  rw [m₀.flags,piles,trimmed_at,rebuilt,ite_eq_right a]
  exact ⟨a,flat⟩

end

/-! The original two legs of each uncovered real input pair retain their sides and even price sum. -/
theorem ordinary (src : Source A₂ cost (chosen m l.1) (chosen r l.2) τ C s z₀)
    (q : Verified (start z₀ 0) C (Recording.label τ) s)
    (z : r₀ ≤ n) (m₀ : Match n c (tables n r₀ d H (start z₀ 0)))
    (sync : InSync (layout τ) C s y₀) :
    let x := start z₀ 0
    let y := trimmed n (tables n r₀ d H x) x
    Mark.Plain (layout τ) {i | c.virtual i.val = true}
      (leafPrice n (c.strip y)) (Front.paint n y.1.1) := by
  dsimp only
  intro i h
  have a : c.virtual ((layout τ).leg (i,false)).val ≠ true := h
  have b : c.virtual ((layout τ).leg (i,true)).val ≠ true := by
    rw [m₀.flags,← pair_virtual q z (leg_label τ i) d H,← m₀.flags]
    exact a
  rw [m₀.uncovered a,m₀.uncovered b]
  refine ⟨?_,?_⟩
  · rw [← src.filed.trace.paint] at sync
    exact sync.pair i
  change (leafPrice n (start z₀ 0) (τ.fst (.inl i)) +
    leafPrice n (start z₀ 0) (τ.snd (.inl i))) % 2 = 0
  rw [src.filed.trace.fee _ (mem_image_of_mem Sum.inl (mem_univ _))]
  exact τ.even _

theorem exposed_pairs (src : Source A₂ cost (chosen m l.1) (chosen r l.2) τ C s z₀)
    (a₁ : Branched.Chart A₂ cost (chosen m l.1) (chosen r l.2) D₂ z₀ R P₀ g₀ q₀ g₁)
    (q : Verified (start z₀ 0) C (Recording.label τ) s)
    (z : r₀ ≤ n) (m₀ : Match n c (tables n r₀ d H (start z₀ 0)))
    (v : Inverse (start z₀ 0) C (Recording.label τ) r₀ d H V₀) :
    let x := start z₀ 0
    let y := trimmed n (tables n r₀ d H x) x
    Mark.Exposed (layout τ) (Bottom.readPin n y (Wedge.home R))
      (Stock.scope R (others R g₀)) c := by
  obtain ⟨f,w⟩ := (src.raw a₁).visible
  have keys := (Phys.printed a₁.stack.root.data).1
  have t := forest q z (label_fixed τ) v keys w
  refine Mark.exposed (Bottom.fixed t) (flags q z m₀ (label_fixed τ) v keys w)
    (src.real_leaf a₁) ?_
  intro i _ e j
  rw [m₀.flags] at e
  exact (Bottom.fibre t j i).trans (single q z (label_fixed τ) e)

/-! The virtualized top, the original access table and the stripped prices give a complete traceable input for the upper search. -/
theorem entry (src : Source A₂ cost (chosen m l.1) (chosen r l.2) τ C s z₀)
    (a₁ : Branched.Chart A₂ cost (chosen m l.1) (chosen r l.2) D₂ z₀ R P₀ g₀ q₀ g₁)
    (q : Verified (start z₀ 0) C (Recording.label τ) s)
    (z : r₀ ≤ n) (a : (start z₀ 0).1.1.1.1.1.2 = r₀) (h : 0 < H)
    (m₀ : Match n c (tables n r₀ d H (start z₀ 0)))
    (sync : InSync (layout τ) C s y₀)
    (v : Inverse (start z₀ 0) C (Recording.label τ) r₀ d H V₀)
    (names : Names (layout τ) b)
    (sums : ∀ i : Fin n, Pile.Sums i.val ((start z₀ 0).2 i.val))
    (enc : Flip.Encodes y₁.1
      (exposed C (Recording.label τ) (tables n r₀ d H (start z₀ 0)) V₀)
      (Stock.columns n (start z₀ 0))) :
    let x := start z₀ 0
    let y := trimmed n (tables n r₀ d H x) x
    Stock.Traceable R (others R g₀) y c (Bottom.shadesAt (layout τ) c y (Wedge.home R))
      b (Bottom.names y) (Bottom.readPin n y (Wedge.home R)) (Bottom.refresh (c.strip y) y₁) ∧
      Mark.Exposed (layout τ) (Bottom.readPin n y (Wedge.home R))
        (Stock.scope R (others R g₀)) c := by
  refine ⟨?_,exposed_pairs src a₁ q z m₀ v⟩
  obtain ⟨f,w⟩ := (src.raw a₁).visible
  have keys := (Phys.printed a₁.stack.root.data).1
  have u := forest q z (label_fixed τ) v keys w
  have color := src.filed.trace.paint
  obtain ⟨_,st⟩ := q.trimmed_stack z color a₁.stack d H
  obtain ⟨sh,sp,dec,_⟩ := decorate q z d H
  have out := away src a₁ q z m₀
  exact Bottom.frame st u enc a₁.aux.gates names m₀.size (trimmed_sums sums _)
    (fun i l => (out i l).1) (fun i l => (out i l).2)
    (cuts q z color a h m₀ (paired src a₁) (label_fixed τ) v keys w dec)
    (ordinary src q z m₀ sync)

end Projection

/-! Both the initial and reissued directories imply the same search and reversal preconditions. -/
section
variable {x y old : Cabinet F} {e₀ : ↥(chosen r l.2) → Fin n}
  {D h₀ : ℕ} {ρ : Fin n → ℕ} {opt : ℕ × ℕ × Bool}
  {root : Fin n → Fin n} {u₀ : Mem ℕ}
namespace Projection

theorem create_match (n m d : ℕ) (x : Cabinet F) (a : Tables) (b : Addr) (l : IndexStack F) :
    Match n (Stock.create n m d x a b l) a :=
  ⟨rfl,fun i => tab_in _ _ i.isLt⟩

theorem count_rows (n : ℕ) (x : Cabinet F) :
    Stock.rowCount (Stock.columns n x) ≤ x.1.1.1.1.1.2 := by
  rw [Stock.columns_rows]
  apply le_trans _ (card_range x.1.1.1.1.1.2).le
  exact card_le_card_of_injOn Fin.val
    (fun _ e => mem_range.mpr (of_decide_eq_true (Bands.in_rows.mp e).2))
    (fun _ _ _ _ e => Fin.ext e)

theorem ready
    (p : Stationed c b (ticket τ) D d H t N ρ old x)
    (v : Stock.Traceable R (others R g₀) x c
      (Mark.color (layout τ) root {i | c.virtual i.val = true} (leafPrice n (c.strip x)))
      b u₀ root y₀)
    (names : Names (layout τ) b)
    (seen : Mark.Exposed (layout τ) root (Stock.scope R (others R g₀)) c)
    (req : Stock.Entrance (startHubs R x.1.1) x g₀ q₀ r l e₀ b.2.2 opt)
    (u : t < D+2) (f : 5*D+2 ≤ d)
    (max : m+n ≤ N) (room : 12*(n+1) ≤ N) (low : d ≤ 100*(N+1))
    (cap : x.1.1.1.1.1.2 ≤ r₀) (high : r₀ ≤ N) :
    Stock.Stage R x c
      (Mark.color (layout τ) root {i | c.virtual i.val = true} (leafPrice n (c.strip x)))
      b u₀ root y₀ g₀ q₀ r l e₀ opt H N d ∧ Stock.Background n N d r₀ c x := by
  obtain ⟨a,j,w⟩ := p.grant v names seen (Mark.ticket_mem _) u f max room
  have rank := (count_rows n x).trans cap
  exact ⟨⟨v,a,j,w,req,_,names⟩,⟨_,p.prior⟩,⟨_,_,_,p.clock,u,f⟩,low,
    (by omega),p.order,p.sums,rank,(Stock.rowCount_pos req.pos req.sides).trans_le rank,high⟩

end Projection
end

end NR53.Branched.Rescan.Period
