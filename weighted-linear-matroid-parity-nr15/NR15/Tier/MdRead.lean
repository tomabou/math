import NR15.Tier.McDesk
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}
variable {u : Supply F} {l : ℤ} {t p : ℕ} {a : Fin n}
  {h : Plan n u} {base : Rescan.Period.Partition n}

open Book.Double Packing Substitute Substitute.Pool

def page (u : Supply F) (j : ℕ) : Recovery.Labels.Name (Book F) :=
  (((enumerate u.2.1 u.1.1).1 + u.1.2.1 + 1,u.1.1),
    (run u u.1.2.1).2.2.1 j,(run u u.1.2.1).2.2.2)

structure Ticket (h : Plan n u) (w : Fin u.1.2.1) (L : Set (Fin n))
    (a : Fin n) (σ f : Fin n → ℤ) (Q : Tagged F (Fin n) (Fin n)) : Prop where
  area : (field n u w : Set (Fin n)) = L
  empty : Q ∅ 0 0 1 1
  issue : ∃ l : ℤ, Realizes (stretch f a l) σ (forget Q) (stars F a L) ∧
    ∀ (v : Mem F) b d, Recover.Query (stretch f a l) σ a L b d (atN n v) →
      Book.Double.Serves (page u a.val,v) (h.forest (some w)) (Book.responseTo Q a v)

theorem rising_valid (e : Upper.Taped (orderTag n u.1.2).Known r t c ρ π f σ P A₀)
    {d : Upper (Fin n)} (s : c = .rise l d) : t+d.nodes < u.1.2.1 := by
  induction e with
  | real | cut | merge => cases s
  | raise _ _ _ _ _ _ _ _ _ e _ => cases s;exact e.valid
  | adjust _ _ _ ih => exact ih s

theorem page_eq (h : Plan n u) :
    page u a.val = ((h.volume,n),slot u u.1.2.1 a,(run u u.1.2.1).2.2.2) := by
  unfold page
  rw [shade_count,h.width,Plan.volume,Plan.forest,size]
  rfl

set_option maxHeartbeats 2000000 in
theorem ReadyLog.read [NeZero n] (q : ReadyLog n u root)
    (e : Fragment n u root c a σ f P A₀) (inside : a ∈ c.zone) :
    ∃ w, Ticket q.plan w c.zone a σ f (physical c.zone A₀ P) := by
  obtain ⟨t,l,r,ρ,π,k,y,z,w,pin,before,later⟩ := e.reaches
  obtain ⟨base,m,start⟩ := q.start
  subst root
  have gt := rising_valid k.kept.taped rfl
  have lt := lt_of_le_of_lt (Nat.le_add_right t c.nodes) gt
  obtain ⟨first,x⟩ := q.next t lt
  have prev : Away u 0 t c.zone := q.away (Nat.zero_le _) lt.le (fun i _ p => before i p)
  have after : Away u (t+c.nodes+1) u.1.2.1 c.zone :=
    q.away gt le_rfl (fun i a => later i a)
  obtain ⟨v,ticket⟩ := Flow.risen q.plan start k y z x prev w e.odd rfl pin
  have flow := Flow.upper q.plan start k y z x prev w e.odd
  rw [Upper.nodes,← Nat.add_assoc] at flow
  have aligns : Matches u u.1.2.1 c.zone (stretch f a l) σ :=
    flow.aligned.after after q.plan
  have last := ticket.after after inside
  refine ⟨⟨t+c.nodes,v⟩,(last.past _ rfl).2,last.zero,
    l,last.star _ _ aligns,?_⟩
  intro z b d ask
  rw [page_eq q.plan]
  exact last.supplies _ _ aligns _ (Set.eqOn_refl _ _) z b d ask

end NR53.Recovery.Mid.Fir

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}
variable {u : Supply F} {l : ℤ} {t p : ℕ} {a : Fin n}
  {h : Plan n u} {base : Rescan.Period.Partition n}


theorem budget_parts [NeZero n] {V : Type} [Fintype V]
    (z : Plan n u) (b : V → Fin u.1.2.1)
    (d : ∀ i j, i ≠ j → Disjoint (field n u (b i)) (field n u (b j)))
    {δ : ℝ} (e : 2 < δ) :
    ∑ i, balance δ (z.forest (some (b i))) ≤
      linear δ ((shade n u).card + u.1.2.1 + 1) (n + (u.1.2.1+u.1.2.1) + 1) := by
  let a := z.forest none
  have t := a.pieces (fun i => some (some (b i))) (by
      rintro i x ex
      obtain rfl := (Option.some.inj ex).symm
      exact Fir.below)
    (by
      rintro i j ne x y ex ey
      obtain rfl := (Option.some.inj ex).symm
      obtain rfl := (Option.some.inj ey).symm
      exact apart z.laminar (d i j ne))
    (fun _ => alive z.laminar)
  have p := t.cap (fun i => allot_nn e a.M a.S a.Y i)
  have k := (le_add_of_nonneg_left (allot_nn e a.M a.S a.Y a.x)).trans p
  have f := Mid.bound e a
  have g : a.m = (shade n u).card + u.1.2.1+1 := size z.laminar z.halves
  have o : a.N = n+(u.1.2.1+u.1.2.1)+1 := width z.laminar z.halves
  rw [g,o] at f
  exact le_trans k f

end NR53.Recovery.Mid.Fir

