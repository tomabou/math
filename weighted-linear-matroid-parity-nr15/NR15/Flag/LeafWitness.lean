import NR15.Flag.LeafConsent
import NR53.InitLabPeriodStatusView

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}

open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
namespace Bound

open Front.Look

theorem advised_of_marked {base : Mem ℕ} {y : Bool} {t : ℕ} {u : Fin n → Pile F}
    (q : Marked base y t p u L j) : Advised base y t p u L j := by
  induction t generalizing p u L j with
  | zero => trivial
  | succ t ih =>
    intro a
    exact ⟨fun k b l _ => (q a).1 k b l,fun k b => ih ((q a).2 k b)⟩

def AxisPolicy (x : Refill.File F) (o : ℕ) (X : Set (Fin n)) (j : Fin n) (q : Fin n → ℤ) :=
  ∀ ρ, Restitch.Ordering x n ρ → o ≤ x.count → ∀ base, Respects X (ρ o) base →
    ∀ (p : Fin n → ℤ) (h : Fin n → Pile F),
      (∀ i ∈ X, p i = q i) → (∀ i ∈ X, Pile.Same (x.pile n o i) (h i)) →
      ∀ (pivot : Bool) (t : ℕ), Advised base pivot t p h X j


theorem AxisPolicy.change {t : Fin n → ℤ} (u : AxisPolicy x o L j p)
    (l : o ≤ m) (y : ∀ i ∈ L, t i = p i)
    (g : ∀ i ∈ L, x.cell i.val m = x.cell i.val o)
    (e : ∀ i ∈ L, ∀ k, o ≤ k → k < m → ¬Selected x n k i) :
    AxisPolicy x m L j t := by
  intro ρ v c base r₀ p h a b
  apply u ρ v (l.trans c) base (kept_order v l c e r₀) p h
  · exact fun i r => (a i r).trans (y i r)
  intro i r
  have w := b i r
  rwa [File.pile,g i r] at w


def AxisPolicyAt (x : Refill.File F) (o : ℕ) (α : Spin.Structure (Fin n)) (p : Fin n → ℤ) :=
  ∀ i ∈ α.zone, AxisPolicy x o {k | α.together k i} (x.pin n o i) p

theorem AxisPolicyAt.merge (u : AxisPolicyAt x o α p) (v : AxisPolicyAt x k β p)
    (q : Disjoint α.zone β.zone) (z : (tag x n).Span o k β.zone) (t : o ≤ k) :
    AxisPolicyAt x k (.merge α β) p := by
  rintro i (a|a)
  · have g : {w | (Spin.Structure.merge α β).together w i} = {w | α.together w i} := by
      ext w
      exact or_iff_left (fun y => Set.disjoint_left.mp q a (Spin.Structure.member y).2)
    have m : x.pin n k i = x.pin n o i := by
      simp only [File.pin,Refill.after z t (Set.disjoint_left.mp q a)]
    rw [g,m]
    exact (u i a).change t (fun _ _ => rfl)
      (fun _ y => Refill.after z t (Set.disjoint_left.mp q (Spin.Structure.member y).1))
      (fun _ y _ h l b => Set.disjoint_left.mp q (Spin.Structure.member y).1 (z.inside _ h l _ b))
  have g : {w | (Spin.Structure.merge α β).together w i} = {w | β.together w i} := by
    ext w
    exact or_iff_right (fun y => Set.disjoint_left.mp q.symm a (Spin.Structure.member y).2)
  rw [g]
  exact v _ a

theorem AxisPolicyAt.part (u : AxisPolicyAt x o α p) (t : Refill.Tops x E root π p o α B P f G)
    (r : j ∈ centers f α.zone) : AxisPolicy x o (Reader.part f j) j p := by
  have w := u j r.1
  rwa [(t.live r.1).pin,component_eq t.split r.1,r.2] at w

theorem ordinary_policy {a₀ : Fin n → Fin m → Prop}
    {Q : Fin n → Recover.Tagged F (Fin n) (Fin m)}
    (q : Station x a₀ tip ν o α p P f Q) :
    AxisPolicyAt x o α p := by
  intro i y
  rw [component_eq q.split y,(q.live y).pin]
  have e := q.part _ (q.split.inside _ y)
  intro ρ v c base r₀ p h a b pivot t
  exact advised_of_marked (e.safe ρ v c base r₀ p h a b pivot t)

theorem order_rekey {r₀ : ℕ → Fin n → ℕ} (g : Restitch.Ordering x n r₀) :
    Restitch.Ordering (rekey x name) n r₀ := by
  have m (o) (j : Fin n) : LateAt (rekey x name) n o j ↔ LateAt x n o j := by
    rw [LateAt,LateAt,(common_key x name j o).2];rfl
  refine ⟨g.inj,?_,?_,?_⟩
  · intro o h i j a
    rw [m,m] at a
    exact g.same o h i j a
  · intro o h i j a b
    exact g.later o h i j (mt (m _ _).mpr a) ((m _ _).mp b)
  intro o h j a i u b c
  rw [price_eq,price_eq] at b
  rw [(common_key x name i o).2,(common_key x name j o).2,(common_key x name i o).1,
    (common_key x name j o).1]
  exact g.best o h j a i u b c

theorem AxisPolicyAt.revert_keys (u : AxisPolicyAt (rekey x name) o α p)
    (k : ∀ i ∈ α.zone, name i.val = x.root i.val) : AxisPolicyAt x o α p := by
  intro i y
  have r := u i y
  have f : (rekey x name).pin n o i = x.pin n o i := by
    simp only [File.pin,cell_eq (k _ y)]
  rw [f] at r
  intro ρ g c base z q h b a
  apply r ρ (order_rekey g) c base z q h b
  intro j v
  rw [File.pile,cell_eq (k _ (Spin.Structure.member v).1)]
  exact a j v

namespace Spread
variable (w : Spread x name τ b root)
include w

theorem real_policy (q : Orders x a o α π p s P B)
    (r : α.Pairs (localName root))
    (v : ∀ i ∈ α.zone, Recording.label τ (root i) = Recording.label τ i)
    (active : ∀ i ∈ α.zone, ∃ k, ticket τ i k)
    (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (fresh : (tag x n).Fresh o α.zone) :
    AxisPolicyAt x (o+α.nodes) α p := by
  obtain ⟨_,_,e⟩ := w.real_station q r v active base paint fresh
  exact (ordinary_policy e).revert_keys (fun _ h => w.align (v _ h))


end Spread

end Bound
end NR53.Branched.Rescan.Period
