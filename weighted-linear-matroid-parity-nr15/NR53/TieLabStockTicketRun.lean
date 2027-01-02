import NR53.TieLabStockIdleReply

/-! The idle search always fits the lower middle tariff without inspecting a completed new answer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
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
variable {d₀ : Restitch.Slim.Start F}
namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)

include service₀

theorem idle_narrow (q : ¬(chosen r v.2.2).card < (chosen r l.2).card)
    (lim : Limits δ K₀ opt.1 n N N₀ d H r) (p : 0 < opt.1) (de : 0 < δ) :
    machine.InTime (start c x₀ d r l b.2.2 opt) K₀ N₀ 14 := by
  have h := service₀.source
  obtain ⟨pieces,y⟩ := h.image.branches
  apply Engine.total (i₁:=8) (t₀:=10) (o:=14) h.display y lim h.request p de
    (by decide) (by norm_num) (by decide) le_rfl service₀.bill
  let w := start c x₀ d r l b.2.2 opt
  change 3*machine.distance w ≤ K₀*opt.1^8 ∧ usedLabels (m+n) (machine.read w).1 ≤ K₀*opt.1^8
  have o : chosen (m+n) (Recovery.Book.blank F).2.2 = ∅ := by
    ext
    simp [Recovery.Book.blank,Substitute.Pool.noneChosen]
  rw [service₀.no_distance q,usedLabels,service₀.no_labels q,o]
  simp

end Served
end

/-! Three branch bits from the singleton counts, frozen entry mask, and paid ordinary distance. -/
section
open Front Phys Packing Ordinary Restitch Recovery.Extract Substitute.Pool
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {a : I → Launch F} {s : I → Slim.Start F}
open Finset NR53.Interval
variable {h : Settings} {d : Bool} {l y : Answer} {L : ℕ}

abbrev Ticket := Bool × Bool × Bool

def guards (k : ℕ) (a : Settings) (full : Bool) (D j i z : ℕ) : Ticket :=
  let drop := decide (i < j)
  let watch := drop && !full && decide (a.2.1.1^5 ≤ a.2.1.2)
  (drop,watch && decide (radius a ≤ z),watch && decide (k*radius a ≤ D) && decide (0 < i))

def ticket (k : ℕ) (a : Settings) (full : Bool) (l y : Answer) (D : ℕ) :=
  guards k a full D (chosen a.1.1 l.2).card (chosen a.1.1 y.2).card
    (mismatch (chosen a.1.2 y.1) (marked a) (visible a))

theorem moving_iff :
    (ticket k h d l y L).1 = true ↔ (chosen h.1.1 y.2).card < (chosen h.1.1 l.2).card := by
  simp [ticket,guards]

theorem observe_iff :
    (ticket k h d l y L).2.1 = true ↔
      (chosen h.1.1 y.2).card < (chosen h.1.1 l.2).card ∧ d = false ∧
      h.2.1.1^5 ≤ h.2.1.2 ∧ radius h ≤ mismatch (chosen h.1.2 y.1) (marked h) (visible h) := by
  simp [ticket,guards,and_assoc]

theorem retry_iff :
    (ticket k h d l y L).2.2 = true ↔
      (chosen h.1.1 y.2).card < (chosen h.1.1 l.2).card ∧ d = false ∧
      h.2.1.1^5 ≤ h.2.1.2 ∧ k*radius h ≤ L ∧ 0 < (chosen h.1.1 y.2).card := by
  simp [ticket,guards,and_assoc]

/-! Fixed arithmetic and comparison code for the three decisions. -/
theorem fixed_guards (k : ℕ) :
    Fixed F (fun x : Settings × Bool × ℕ × ℕ × ℕ × ℕ =>
      guards k x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  have p := Fixed.var (F:=F) (X:=Settings × Bool × ℕ × ℕ × ℕ × ℕ)
  have a := p.fst.snd.fst
  have b := p.snd.snd.snd
  have g := b.snd.fst.lt b.fst
  have w := (g.both p.snd.fst.neg).both ((a.fst.seq (fixed_power 5)).leN a.snd)
  have R := a.fst.seq (fixed_power 8)
  exact g.pair ((w.both (R.leN b.snd.snd)).pair
    ((w.both (((Fixed.num k).times R).leN p.snd.snd.fst)).both ((Fixed.num 0).lt b.snd.fst)))

/-! The two singleton counts and the mismatch are charged as separate linear scans. -/
theorem pay_ticket (k : ℕ) (a : I → Settings) (d : I → Bool) (l y : I → Answer)
    (L : I → ℕ) (u : Budget T) (p : ∀ i, ((a i).1.1:ℝ) ≤ T i)
    (q : ∀ i, ((a i).1.2:ℝ) ≤ T i) :
    Paid F (fun i => (a i,d i,l i,y i,L i)) (fun i => ticket k (a i) (d i) (l i) (y i) (L i)) T := by
  have b := Paid.input (F:=F) (a:=fun i => (a i,d i,l i,y i,L i)) (T:=T)
  have c := b.fst
  have v := b.snd.snd
  have s := (c.fst.fst.pair v.fst.snd).seq
    (pay_card (fun i => (a i).1.1) (fun i => (l i).2) u p)
  have t := (c.fst.fst.pair v.snd.fst.snd).seq
    (pay_card (fun i => (a i).1.1) (fun i => (y i).2) u p)
  have g := (c.fst.snd.pair (v.snd.fst.fst.pair c.snd.snd)).seq
    (pay_mismatch (fun i => (a i).1.2) (fun i => (y i).1)
      (fun i => (a i).2.2.1) (fun i => (a i).2.2.2) u q)
  exact (c.pair (b.snd.fst.pair (v.snd.snd.pair (s.pair (t.pair g))))).thenFixed (fixed_guards k) u

/-! The search cost covers a scan of each input axis. -/
theorem search_funds (k : ℕ) (de : 0 < δ) (N j : ℕ) {o : NR53.Interval.Request F}
    (p : 0 < o.2.1) : (N:ℝ) ≤ searchCost k δ N j o := by
  have w : 0 < fee k o := (pow_pos p 14).trans_le (short_cost p)
  have s : 0 < searchUnits k j o := by unfold searchUnits;omega
  have b : (N:ℝ) ≤ NR53.Interval.rate δ o.2.1 N := Ordinary.Route.multiplier_ge (pow_pos p _) de.le N
  unfold searchCost
  have t := (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans b) (Nat.one_le_cast.mpr s))
  exact (b.trans t).trans
    (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans (b.trans t)) (Nat.one_le_cast.mpr (logFactor_pos N)))

def Engine.flags (e : Engine F k δ) (a : Settings) (w : Launch F) :=
  ticket k a w.2.2.2.2 w.2.1.2.1 (e.report w).2 (e.distance w)

/-! Use the very same returned answer and distance in the subsequent three tests. -/
theorem Engine.attach (e : Engine F k δ) (a : I → Launch F) (s : I → Slim.Start F)
    (y : I → Context F) (h : I → Settings)
    (p : Paced F (fun i => ((a i).noBook,s i)) (fun i => (e.report (a i),e.distance (a i))) T Q)
    (u : Budget T) (r : ∀ i, ((h i).1.1:ℝ) ≤ T i) (m : ∀ i, ((h i).1.2:ℝ) ≤ T i) :
    Paced F (fun i => (h i,((a i).noBook,s i),Uncut.thin (a i).1.1.2,y i))
      (fun i => (((e.delivery (a i) (y i)).fromCabinet,(e.report (a i)).2,e.distance (a i)),
        e.flags (h i) (a i))) T Q := by
  have b := Paced.input (F:=F) (T:=T) (Q:=Q)
    (a:=fun i => (h i,((a i).noBook,s i),Uncut.thin (a i).1.1.2,y i))
  have t := b.snd.fst.fst.snd
  have c := b.fst.pair (t.snd.snd.snd.pair t.fst.snd.fst)
  have g := c.pair (b.snd.seq (e.exchange a s y p))
  refine g.thenPaid ?_
  have v := Paid.input (F:=F) (T:=T)
    (a:=fun i => ((h i,(a i).2.2.2.2,(a i).2.1.2.1),
      (e.delivery (a i) (y i)).fromCabinet,(e.report (a i)).2,e.distance (a i)))
  exact v.snd.pair ((v.fst.fst.pair (v.fst.snd.fst.pair (v.fst.snd.snd.pair v.snd.snd))).seq
    (pay_ticket k h _ _ _ _ u r m))

/-! One paid ordinary evaluation with all data and tests needed to continue a period. -/
theorem Engine.ticket_run (e : Engine F k δ) {N j : I → ℕ}
    (de : 0 < δ) (a : I → Launch F) (s : I → Slim.Start F) (y : I → Context F)
    (h : I → Settings) (q : ∀ i, Rated e (a i) (s i) K (N i) (j i))
    (p : ∀ i, 0 < (a i).2.2.1) (b : ∀ i, 0 < N i)
    (r : ∀ i, (h i).1.1 ≤ N i) (m : ∀ i, (h i).1.2 ≤ N i) (Q : I → ℕ) :
    Paced F (fun i => (h i,((a i).noBook,s i),Uncut.thin (a i).1.1.2,y i))
      (fun i => (((e.delivery (a i) (y i)).fromCabinet,(e.report (a i)).2,e.distance (a i)),
        e.flags (h i) (a i)))
      (fun i => searchCost k δ (N i) (j i) (Packing.dispatch (order (a i)))) Q := by
  have f (i) := search_funds k de (N i) (j i) (o:=Packing.dispatch (order (a i))) (p i)
  exact e.attach a s y h (e.rated_run de a s q Q)
    (fun i => (Nat.one_le_cast.mpr (b i)).trans (f i))
    (fun i => (Nat.cast_le.mpr (r i)).trans (f i))
    (fun i => (Nat.cast_le.mpr (m i)).trans (f i))

end

end NR53.Branched.Rescan.Period.Stock
