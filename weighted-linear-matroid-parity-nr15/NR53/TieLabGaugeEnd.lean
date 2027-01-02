import NR53.TieLabGaugeTrim

/-! A pairwise basis change acts on the raw side of every remaining old route. Durations, active coordinates, old prices and exposed contacts do not depend on this representation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Gauge
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Old
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}
open Wedge.Spin.Fold Branched.Reduce
variable {xs ys : List (Slip F (Fin n))} {z₀ : Reduce.Peel.State F}
  {γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {b₀ : Slip F (Fin n)} {l₀ : X}
  {G : Matrix (Fin n) (Fin n) F} {mp : Mem (ℕ × F × F)} {g : Fin n → Y}
open Postorder.Split Contacts.Remap.Runs
variable {cuts : Postorder.Split.Table} {init π' p' : Fin n → ℤ} {κ' : Replace.Packet F}
  {G' : Matrix (Fin n) (Fin n) F} {fees' : Mem ℤ}

theorem relabel_twice (M : (Fin n → F) →ₗ[F] (Fin n → F)) (G G' : Matrix (Fin n) (Fin n) F) :
    relabel (relabel M G) G' = relabel M (G'*G) := by
  apply LinearMap.ext
  intro x
  simp only [relabel,Matrix.transpose_mul,LinearMap.comp_apply,Matrix.toLin'_apply,
    Matrix.mulVec_mulVec]

theorem relabel_one (M : (Fin n → F) →ₗ[F] (Fin n → F)) : relabel M 1 = M := by
  apply LinearMap.ext
  intro x
  simp [relabel]

theorem retained (v : Pulls D M (relabel W G)) (G' : Matrix (Fin n) (Fin n) F) :
    Pulls D (relabel M G') (relabel W (G'*G)) := by
  rw [← relabel_twice]
  exact fun x => v _

def shifted (u : Route F n Y) (G : Matrix (Fin n) (Fin n) F) : Route F n Y :=
  {u with basis := fun k => relabel (u.basis k) G}

theorem row (g : Row u color k) (G : Matrix (Fin n) (Fin n) F) :
    Row (shifted u G) color k := by
  refine ⟨g.positive,g.held,g.closed,g.off,g.support,g.alt,g.sides,g.feasible,g.join,g.costs,
    g.table,?_⟩
  change relabel (u.basis (k+1)) _ = _
  rw [g.move]
  rfl

theorem interval (h : Segment u color o b s) (G : Matrix (Fin n) (Fin n) F) :
    Segment (shifted u G) color o b s :=
  ⟨h.positive,fun _ v => row (h.rows _ v) G,h.same⟩

theorem start_point (t : CheckPoint τ u a color init 0 (firstTape F n) init init) :
    CheckPoint τ (shifted u 1) a color init 0 (firstTape F n) init init := by
  obtain ⟨β,D,M,z⟩ := t.table
  refine ⟨⟨β,D,M,?_⟩,t.used⟩
  simp only [shifted,relabel_one]
  exact z

/-! At a completed block, remove all two-coordinate changes and run an empty exchange on the remaining forest. The concrete output can be used directly as the next input. -/
structure Station (τ : Reprice.Task X n) (u : Route F n Y) (a : ℕ) (color : Fin n → Bool)
    (init : Fin n → ℤ) (k : ℕ) (κ : Replace.Packet F) (π p : Fin n → ℤ)
    (G : Matrix (Fin n) (Fin n) F) : Prop where
  pair : PairMap τ G
  table : ∃ β D M, Retie.Polished τ (u.owner k) a κ β (u.contact k) D M
    (relabel (u.basis k) G) π p (u.price k) color
  used : ∀ i, |π i - init i| + (spanAt κ i.val:ℤ) ≤ u.tall k i

theorem Station.current (h : Station τ u a color init k κ π p G) :
    CheckPoint τ (shifted u G) a color init k κ π p := by
  obtain ⟨β,D,M,d⟩ := h.table
  exact ⟨⟨β,D,M,d.table⟩,h.used⟩

def renewed (n : ℕ) (zp : Reduce.Peel.State F) := Retie.next n zp.1 zp.2.2
def now (n : ℕ) (zp : Reduce.Peel.State F) := Retie.price n zp.1 zp.2.2

structure After (τ : Reprice.Task X n) (u : Route F n Y) (a : ℕ) (color : Fin n → Bool)
    (init : Fin n → ℤ) (k : ℕ) (κ : Replace.Packet F) (G : Matrix (Fin n) (Fin n) F)
    (zp : Reduce.Peel.State F) : Prop where
  trace : Reduce.Peel.Trace n κ zp.1
  next : Station τ u a color init k (renewed n zp) (rawFee n zp.2.2) (now n zp)
    (axesMap τ zp.2.1 * G)

set_option maxHeartbeats 1050000 in
theorem following (t : CheckPoint τ (shifted u G) a color init k κ π p)
    (d : PairMap τ G) (fee : ∀ i, π i = fees i.val) :
    After τ u a color init k κ G (trim n κ fees) := by
  obtain ⟨β,D,M,e⟩ := t.table
  obtain ⟨J,w⟩ := e.book
  obtain ⟨γ,c⟩ := trimmed w (Refill.odd _ _) fee e.toll
  let R := trim n κ fees
  let X := axesMap τ R.2.1
  have v : ChildrenAt τ (u.owner k) a R.1 γ (u.contact k) D
      (relabel M X) (relabel (u.basis k) (X*G)) (rawFee n R.2.2) p (u.price k) color :=
    ⟨e.rows,c.costs,e.signs,fun i j b => e.sub _ _ (c.shape.cross b),e.split,e.unit,
      e.price,e.sides,retained (W:=u.basis k) (G:=G) e.link X,_,c.book⟩
  obtain ⟨D',N,h⟩ := Retie.polished (fees:=R.2.2) v (fun _ => rfl)
  refine ⟨c.trace,c.pair.comp d,⟨γ,D',N,h⟩,?_⟩
  intro i
  have r : |π i - init i| + (spanAt κ i.val:ℤ) ≤ u.tall k i := t.used i
  have l := c.spent i
  have m := abs_sub_le (rawFee n (trim n κ fees).2.2 i) (π i) (init i)
  rw [renewed,Retie.len]
  omega

/-! A whole repair is a sequence of single-source calls separated only by compression and empty exchanges. The basis products are tracked on the input side of the old route. -/
section

def fresh (κ : Replace.Packet F) (π : Fin n → ℤ) := trim n κ (padAxes π 0)
def resume (κ : Replace.Packet F) (π : Fin n → ℤ) := renewed n (fresh κ π)
def charges (κ : Replace.Packet F) (π : Fin n → ℤ) := rawFee n (fresh κ π).2.2
def quotes (κ : Replace.Packet F) (π : Fin n → ℤ) := now n (fresh κ π)
def turn (τ : Reprice.Task X n) (κ : Replace.Packet F) (π : Fin n → ℤ)
    (G : Matrix (Fin n) (Fin n) F) := axesMap τ (fresh κ π).2.1 * G

inductive Run (τ : Reprice.Task X n) (u : Route F n Y) (a : ℕ) (color : Fin n → Bool)
    (init : Fin n → ℤ) (cuts : Postorder.Split.Table) :
    ℕ → Replace.Packet F → (Fin n → ℤ) → (Fin n → ℤ) → Matrix (Fin n) (Fin n) F → Prop where
  | start :
      Run τ u a color init cuts 0 (resume (firstTape F n) init) (charges (firstTape F n) init)
        (quotes (firstTape F n) init) (turn τ (firstTape F n) init 1)
  | step {k : ℕ} {κ κ' : Replace.Packet F} {π p π' p' : Fin n → ℤ}
      {G : Matrix (Fin n) (Fin n) F}
      (e : k < cuts.1) (earlier : Run τ u a color init cuts k κ π p G)
      (run : Journey τ (shifted u G) a color (Postorder.Split.cut cuts k) (blockSize cuts k)
        (u.blockTop cuts k) κ π p κ' π' p') :
      Run τ u a color init cuts (k+1) (resume κ' π') (charges κ' π') (quotes κ' π')
        (turn τ κ' π' G)

namespace Run
variable (flow : Schedule u color m cuts)
  (start₀ : CheckPoint τ u a color init 0 (firstTape F n) init init)
include flow start₀

theorem verified (v : Run τ u a color init cuts k κ π p G) :
    Station τ u a color init (Postorder.Split.cut cuts k) κ π p G := by
  induction v with
  | start =>
    rw [flow.blocks.zero]
    exact (following (start_point start₀) (PairMap.one τ)
      (fees:=padAxes init 0) (fun i => (pad_axis _ _ i).symm)).next
  | @step k _ _ _ _ π' _ G e _ r s =>
    rw [← flow.length e]
    have d := (interval (flow.interval e) G).resume s.current r
    exact (following d s.pair (fees:=padAxes π' 0) (fun i => (pad_axis _ _ i).symm)).next

end Run

end

/-! At the end of a fully normalized repair, the exact raw matrix is the congruence by the accumulated pair product. The output is itself clean and ranked. -/
theorem unmask (e : Retie.Polished τ g a κ β C D M W π p P color)
    (v : Alt C) (h : AllowedAcross g P (Branched.signs color) C) :
    Footprint true κ β (Recording.label τ) π p (tones n a)
      (Uncut.change C W) (transport D C) M := by
  obtain ⟨_,b⟩ := e.clean
  have x := b.correct (Refill.odd _ _) e.table.signs _ (outer_ok e.table v h)
  rw [Old.boundary,add_comm (onChildren _ _),sub_add_cancel] at x
  rwa [x.chart.trans (e.table.link.change C)] at x

structure Restitched (τ : Reprice.Task X n) (y : Refill.File F)
    (β : Spin.Structure (Fin n)) (p init : Fin n → ℤ)
    (J C : Matrix (Fin n) (Fin n) F) (W : (Fin n → F) →ₗ[F] (Fin n → F))
    (κ' : Replace.Packet F) (π' p' : Fin n → ℤ) (G : Matrix (Fin n) (Fin n) F) : Prop where
  pair : PairMap τ G
  toll : Tolls τ π'
  pending : ∃ (γ : Spin.Structure (Fin n)) (D : Matrix (Fin n) (Fin n) F)
      (M : (Fin n → F) →ₗ[F] (Fin n → F)),
    (∀ i j, γ.together i j → β.together i j) ∧
    (∀ i j, D i j ≠ 0 → β.together i j) ∧
    IsUnit D ∧ Carries p p' D ∧ Preserves D (rowBits n y.rows) (rowBits n y.rows) ∧
    Pulls D M (relabel W G) ∧ Restitch.Played (orderTag n κ') γ.zone π' ∧
    Footprint true κ' γ (Recording.label τ) π' p' (tones n y.rows)
      (transport G J) (transport D C) M
  lengths : ∀ i : Fin n, |π' i - init i| + (spanAt κ' i.val:ℤ) ≤ (spanAt y.tape i.val:ℤ)

theorem conclude_run (z : Scene τ y r β p init J C W cuts H)
    (x : Run τ (Old.replay τ y H) y.rows (rowBits n y.rows) init cuts cuts.1 κ' π' p' G) :
    Restitched τ y β p init J C W κ' π' p' G := by
  have t := x.verified z.flow z.start
  rw [z.flow.blocks.last] at t
  obtain ⟨γ,D,M,e⟩ := t.table
  rw [z.end_matrix] at e
  change Retie.Polished τ (owner (Recording.label τ) y.tape y.count) y.rows κ' γ C D M
    (relabel (basis n y.tape y.count) G) π' p' (y.price n y.count) (rowBits n y.rows) at e
  rw [z.end_basis,z.end_price] at e
  have v : Alt C := by
    rw [← z.end_matrix]
    exact Form.table_alt _ _
  have b := unmask e v z.cross
  rw [relabel_chart,← z.chart] at b
  have h := e.table
  refine ⟨t.pair,h.toll,⟨γ,D,M,fun i j d => (z.groups i j).mp (h.sub _ _ d),
    fun i j d => (z.groups i j).mp (h.split _ _ d),h.unit,h.price,h.sides,h.link,e.played,b⟩,?_⟩
  exact fun i => (t.used i).trans_eq (final_length _ _ _ _)

end NR53.Repair.Actual.Gauge
