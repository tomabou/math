import NR15.Tier.JaDock
import NR15.Tier.IgPacket
import NR15.Tier.IfShortest
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Recovery Rack Recovery.Book Recovery.Extract Recovery.Book.Double
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
variable {π σ : Fin x.n → ℤ} {v : Mem ℤ} {c : Mem ℕ} {d : Deck}
variable {g : Grid F} {t : ℕ} {r : Register F} {z : Region} {f : ℕ → Option z.H}
  {y : Ordinary.Answer}
open Wedge Recover
variable [DecidableEq F] {Q : H → Tagged F (Fin x.n) (Fin r.1.2)}
  {cost : Fin r.1.2 → ℤ} {A : Form F (Fin x.n → F)} {L : H → Set (Fin r.1.2)}


structure Junction (x : Board) (r : Register F) (t : ℕ) (z : Region)
    {D : Skew.Family F (Fin x.n) U} (R : Hubs D H) (S : Set H) (π σ : Fin x.n → ℤ)
    (A : Form F (Fin x.n → F)) (Q : H → Tagged F (Fin x.n) (Fin r.1.2)) (cost : Fin r.1.2 → ℤ)
    (L : H → Set (Fin r.1.2)) (f : ℕ → Option z.H) : Prop where
  rows : (marked x).card ≤ z.m
  axes : x.n ≤ z.N
  names : r.1.2 ≤ z.N
  init : r.1.1 = z.m
  refs : Links (x.deck r.2.1 id) z f
  data : ∀ i, r.2.1 i.val = π i
  side : ∀ i, σ i = sign (x.row i.val)
  prices : Groups.Prices R S π σ A Q cost L
  small : ∀ k ∈ S, UnitAtEmpty (Q k)
  star : ∀ k ∈ S, Realizes π σ (forget (Q k)) (virtuals R k)
  issue : ∀ u, R.tag u ∈ S → ∀ B, Set.EqOn B r.2.2.2 {j | j < t} →
    Supplies (Q (R.tag u)) (R.hub (R.tag u)) {i | R.ofAxis i = R.tag u} π σ
      (r.2.2.1 (R.hub (R.tag u)).val) ((f (R.tip u).val).map z.atNode)
      r.1.1 B

def Board.sent (x : Board) (g : Grid F) (r : Register F) (t : ℕ) (y : Ordinary.Answer) :=
  feed (x.packet_lit g r t) y

theorem Board.before_sent (x : Board) (g : Grid F) (r : Register F) (t : ℕ)
    (y : Ordinary.Answer) :
    Set.EqOn (x.sent g r t y).1.2.2 r.2.2.2 {j | j < t} := by
  intro i h
  change i < t at h
  change store (store r.2.2.2 t _) t _ i = r.2.2.2 i
  simp [store,h.ne]

namespace Junction
variable (w : Junction x r t z R S π σ A Q cost L f)
include w

theorem dock (g : Grid F) (y : Ordinary.Answer) :
    Roof.Dock (x.sent g r t y) z f R S π σ Q := by
  refine ⟨size_feed.trans (x.size_at_lit g r t),rfl,w.init,w.names,?_,rfl,?_,
    fun _ _ => selector_feed _,?_,?_,?_,?_⟩
  · exact (size_feed.trans (x.size_at_lit g r t)).le.trans w.axes
  · exact root_feed.trans (x.root_at_lit g r t)
  · refine ⟨g,?_⟩
    exact input_feed.trans (x.input_at_lit g r t)
  · refine ⟨marked x,w.rows,?_⟩
    intro i h
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold Board.sent at h
    rw [sheet_feed,(data_fill (i.isLt.trans_eq (x.size_at_lit g r t).symm)).1,
      x.sheet_at_lit,(reads ..).row] at h
    exact h
  · unfold Board.sent
    rw [sheet_feed]
    apply from_link
    · rw [x.sheet_at_lit,x.size_at_lit];rfl
    · rw [x.sheet_at_lit];exact w.refs
  intro i h
  unfold Board.sent
  rw [link_feed,x.link_at_lit]
  exact w.issue i h _ (x.before_sent g r t y)

variable [Fintype U] {h : Ready x R S} {δ : ℝ} {solve : Book.Solver F} {k : ℕ}

theorem run (a : Ready.Access h g) (o : (x.bloom g).Index h.fan)
    (v : Loom.Nearest (x:=x.bloom g) (d:=h.fan) (h.rack_lit o) D.B y) (s : Roof.Solves δ solve k) :
    let Z := Extract.fixed (x:=x.bloom g) (d:=h.fan) (h.rack_lit o) y
    let b := x.sent g r t y
    let Y := (solve.run b).1
    Z.card = 2 ∧ Groups.Result Q S Z π σ A cost Y ∧
    ((solve.run b).2:ℝ) ≤ k * Roof.bill (9/4+δ) z b Y ∧
    (Double.shortPage b).n true ≤ 1 + 2*(Substitute.Pool.chosen r.1.2 Y.2.2).card := by
  have m := Ready.table_lit r t a o
  obtain ⟨T,l,b⟩ := m.capped (h.fit_lit o) v
  have p : (Extract.fixed (x:=x.bloom g) (d:=h.fan) (h.rack_lit o) y).card = 2 := by
    have e := Extract.number (x:=x.bloom g) (d:=h.fan) (a:=h.rack_lit o) v.sub
    have j := card_sdiff_add_card_eq_card v.sub
    rw [v.two,Loom.loose_count] at j
    omega
  refine ⟨p,(w.dock g y).run ?_ ?_ w.prices w.small w.star p b s⟩
  · unfold Board.sent
    rw [sheet_feed,input_feed]
    exact l
  · unfold Board.sent
    rw [sheet_feed]
    apply m.typed_at
    rw [x.sheet_at_lit]
    exact (reads ..).typed h w.data w.side

end Junction

end NR53.Packing
