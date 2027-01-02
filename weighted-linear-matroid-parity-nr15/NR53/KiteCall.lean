import NR53.KiteResolve

/-! A register layout specifies row budgets and the physical responses available at each hub. The root page may be changed independently. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset Skew Skew.Hubs Wedge Wedge.Recover
open Rack Recovery Recovery.Book Front Ordinary
open Recovery.Extract Substitute.Pool NR53.Interval Branched.Rescan.Period

section
variable {F U H : Type} [Field F] [DecidableEq F] {x : Board}
  {D : Skew.Family F (Fin x.n) U} {R : Hubs D H} {S : Set H}
  {π σ : Fin x.n → ℤ} {g : Grid F} {r : Register F}
  {Q : H → Tagged F (Fin x.n) (Fin r.1.2)}
  {δ β : ℝ} {m W j k : ℕ} {p₀ : Solver F} {w : H → ℕ}

structure Supplied (δ : ℝ) (p₀ : Solver F) (β : ℝ) (m W j : ℕ)
    (x : Board) (r : Register F) {D : Skew.Family F (Fin x.n) U}
    (R : Hubs D H) (S : Set H) (π σ : Fin x.n → ℤ)
    (Q : H → Tagged F (Fin x.n) (Fin r.1.2)) (w : H → ℕ) : Prop where
  pos : 0 < m
  width : m ≤ W
  labels : r.1.2 ≤ W
  axes : x.n ≤ W
  depth : j+1 ≤ r.1.1
  budget : ∃ K : Finset H, S ⊆ ↑K ∧ ∑ k ∈ K, w k ≤ m
  fuel : m ≤ r.1.1
  rows : (marked x).card ≤ m
  nonneg : 0 ≤ β
  lower : ∀ k ∈ S,
    Realizes π σ (forget (Q k)) (stars F (R.hub k) {i | R.ofAxis i = k}) ∧
    ∀ v, Served δ p₀ β W j (w k) (r.1,r.2.2.1 (R.hub k).val,store r.2.2.2 0 v)
      (Q k) (R.hub k) {i | R.ofAxis i = k} π σ

theorem Board.child_feed (g : Grid F) (r : Register F) (y : Answer) (i : ℕ) :
    child (Book.feed (x.packet g r) y) i =
      (r.1,r.2.2.1 i,store r.2.2.2 0 (fed (x.packet g r) y)) := by
  rw [child,link_feed,x.link_at]
  change (r.1,r.2.2.1 i,store (store r.2.2.2 0 (x.cover g r.2.1 r.2.2.1)) 0
    (fed (x.packet g r) y)) = _
  congr 2
  funext j
  by_cases e : j = 0 <;> simp [store,e]

/-! The deck built by the physical packing program supports all ordinary answers with the supplied row and width budgets. -/
theorem Supplied.venue (v : Supplied δ p₀ β m W j x r R S π σ Q w)
    (h : Ready x R S) (a : ∀ i, r.2.1 i.val = π i)
    (s : ∀ i, σ i = sign (x.row i.val)) (g : Grid F) :
    Venue δ p₀ β m W j (x.packet g r) R S π σ Q w := by
  refine ⟨v.pos,v.width,v.labels,v.axes,v.depth,v.budget,v.fuel,?_,⟨g,x.input_at g r⟩,
    rfl,x.root_at g r,?_,v.nonneg,?_⟩
  · refine ⟨marked x,v.rows,fun i e => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [x.sheet_at,(reads _ _ _).row] at e
    exact e
  · rw [x.sheet_at]
    exact (reads _ _ _).typed h a s
  · intro k sk
    refine ⟨(v.lower k sk).1,fun y => ?_⟩
    rw [Board.child_feed]
    exact (v.lower k sk).2 _

end

/-! Combine the physical layout with both masks of the actual ordinary result and the inverse permutation of the free singletons. -/
section
variable {F U H : Type} [Field F] [DecidableEq F]
  {a : Command F} {D : Skew.Family F (Fin a.1.1.1) U} {R : Hubs D H} {S : Set H}
  {π σ : Fin a.1.1.1 → ℤ} {Q : H → Tagged F (Fin a.1.1.1) (Fin a.2.1.1.2)}
  {A : Form F (Fin a.1.1.1 → F)} {cost : Fin a.2.1.1.2 → ℤ} {B : H → Set (Fin a.2.1.1.2)}
  {u : ↥(chosen a.2.2.1.1 a.2.2.1.2.1.2) → Fin a.1.1.1}
  {δ β : ℝ} {m W j k n : ℕ} {p : Extract.Machine F k δ} {w : H → ℕ}

set_option maxHeartbeats 370000 in
theorem Supplied.issue [Fintype U] (v : Supplied δ p.small β m W j (base a.1) a.2.1 R S π σ Q w)
    (kp : 0 < k) (hs : Allowed (dispatch a) n)
    {h : Ready (base a.1) R S} (shown : h.Shown a.1.2.2.1)
    (price : ∀ i, a.2.1.2.1 i.val = π i)
    (row : ∀ i, σ i = sign ((base a.1).row i.val))
    (pr : Groups.Prices R S π σ A Q cost B)
    (asgn : Assignment (base a.1) u a.2.2.1.2.2) :
    let t := p.reader.run (makeJob a)
    Residual k (dispatch a) a.2.1.1.2 a.2.2.1.1 a.2.2.1.2.1 R S u π σ A Q cost t.1 ∧
      p.invoice β m W j n (dispatch a) a.2.2.1.1 a.2.1.1.2 t.1.1 t.2 := by
  obtain ⟨o⟩ := h.numbered a.1.2.2.1
  obtain ⟨q,hq,hz⟩ := h.assignment asgn a.1.2.2.1
  have l := v.venue h price row a.1.2.2.1
  exact Venue.resolve_job (p:=p) (z:=dispatch a) (s:=a.2.2.1.2.1) (e:=q)
    (d:=h.fan) (a:=h.rack o) (u₁:=u)
    (f:=relabel (base a.1) (compact a.1).k a.2.2.1.1 a.2.2.1.2.2)
    kp l hs (Ready.describes shown o) (Ready.table a.2.1 shown o) (h.fit o) pr hq hz

/-! One deterministic physical program pays for building the compact instance, ordinary search, tagged recovery and decoding. -/
def issuedCost (p : Extract.Machine F k δ) (β : ℝ) (m W j n : ℕ) (a : Command F)
    (t : Extract.Readout F × ℕ) :=
  ∃ b, b ≤ 3*(dispatch a).1.length t.1.1.1 ∧ (t.2:ℝ) ≤
    p.prepareC * startTime a +
      (p.amount β m W j n (dispatch a) a.2.1.1.2 b t.1.1 +
        p.decodeC * ((a.2.2.1.1:ℝ)+a.2.1.1.2+1))

theorem Supplied.run [Fintype U] (v : Supplied δ p.small β m W j (base a.1) a.2.1 R S π σ Q w)
    (kp : 0 < k) (hs : Allowed (dispatch a) n)
    {h : Ready (base a.1) R S} (shown : h.Shown a.1.2.2.1)
    (price : ∀ i, a.2.1.2.1 i.val = π i)
    (row : ∀ i, σ i = sign ((base a.1).row i.val))
    (pr : Groups.Prices R S π σ A Q cost B)
    (asgn : Assignment (base a.1) u a.2.2.1.2.2) :
    let t := p.code.run a
    Residual k (dispatch a) a.2.1.1.2 a.2.2.1.1 a.2.2.1.2.1 R S u π σ A Q cost t.1 ∧
      issuedCost p β m W j n a t := by
  obtain ⟨z,b,g,c⟩ := v.issue (p:=p) kp hs shown price row pr asgn
  rw [p.code_run]
  refine ⟨z,b,g,?_⟩
  simp only [Nat.cast_add]
  exact add_le_add (p.front a).2 c

end

end NR53.Packing
