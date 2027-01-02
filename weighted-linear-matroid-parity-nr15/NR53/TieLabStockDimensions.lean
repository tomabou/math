import NR53.TieLabStockTrimPay

/-! Compute the distance between initial and final ordinary masks while the actual engine result is still local. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
section
open Front Phys Packing Ordinary Restitch Recovery.Extract Substitute.Pool
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {a : I → Launch F} {s : I → Slim.Start F}

section
open Rack.Loom

def distance (w : Launch F) (v : Recovery.Extract.Readout F) :=
  (Packing.dispatch (order w)).1.length v.1.1

structure Dimensions (w : Launch F) (t : ℝ) : Prop where
  lit : aspect w.1.1.2.1.1.1.1 ≤ t
  pos : 0 < (Packing.dispatch (order w)).1.r
  matrix : ((Packing.dispatch (order w)).1.r:ℝ) *
    spanSize (Packing.dispatch (order w)).1.baseInput ≤ t

theorem pay_distance (a : I → Launch F) (v : I → Recovery.Extract.Readout F)
    (h : ∀ i, Dimensions (a i) (T i)) :
    Paid F (fun i => (a i,v i)) (fun i => distance (a i) (v i)) T := by
  let x := fun i => Packing.dispatch (order (a i))
  have w : Budget T := fun i => (aspect_bound _).trans (h i).lit
  have u := Paid.input (F:=F) (a:=fun i => (a i,v i)) (T:=T)
  have y := u.fst.fst.fst.snd.fst.fst.seq ((Front.lit_cost _).mono (fun i => (h i).lit))
  have q : Paid F (fun i => (a i,v i)) (fun i => (x i).1) T :=
    y.seq (Packing.pay_compact _ w (fun i => (aspect_box _).2.1.trans (h i).lit))
  have t := q.seq (enter (fun i => (x i).1) (fun i => (h i).pos) (fun i => (h i).matrix))
  have b (i) : ((x i).1.baseInput.pairs:ℝ) ≤ T i := by
    have l : (x i).1.baseInput.pairs ≤ spanSize (x i).1.baseInput := by
      unfold spanSize;omega
    exact (Nat.cast_le.mpr l).trans
      ((le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (h i).pos)).trans (h i).matrix)
  have p := t.fst.fst.fst.snd.pair (t.fst.snd.fst.pair u.snd.fst.fst.fst)
  refine (p.seq (Route.paid_delta (fun i => (x i).1.baseInput) (fun i => (x i).1.start)
    (fun i => (v i).1.1) w b)).congr ?_
  intro i
  rw [Route.delta,show pairsAt (x i).1.baseInput (x i).1.start =
    Rack.givenPairs (x i).1.p (x i).1.k from Rack.given_mask (x i).1.tray]
  rfl

end

/-! One run supplies both the masks and the distance used by the continuation test. -/
def Engine.distance (e : Engine F k δ) (w : Launch F) := Stock.distance w (e.read w)

def measuredSeal (F : Type) : Scope.Seal F (Visible × ℕ) :=
  .pair (maskSeal F) (.one (.nat 0))

theorem Engine.evaluate_both (e : Engine F k δ) (d : ∀ i, Dimensions (a i) (T i))
    (h : ∀ i, ((e.code.run (a i)).2:ℝ) ≤ C * T i) :
    Paid F a (fun i => (selectedMasks (e.read (a i)),e.distance (a i))) T := by
  have w : Budget T := fun i => (aspect_bound _).trans (d i).lit
  obtain ⟨u,t⟩ := exists_nat_ge C
  have y : Paid F a (fun i => e.read (a i)) T :=
    ⟨e.code,u,fun i => ⟨rfl,(h i).trans (mul_le_mul_of_nonneg_right t
      (zero_le_one.trans (w i)))⟩⟩
  have z := Paid.input (F:=F) (a:=fun i => (a i,e.read (a i))) (T:=T)
  exact (Paid.input.pair y).seq
    ((z.snd.fst.snd.snd.snd.pair z.snd.snd).pair (pay_distance a _ d))

theorem Engine.local_both (e : Engine F k δ) (j : ∀ i, (a i).Stored (s i))
    (d : ∀ i, Dimensions (a i) (T i))
    (h : ∀ i, ((e.code.run (a i)).2:ℝ) ≤ C * T i) :
    Paid F (fun i => ((((a i).noBook,s i),Slim.indexed (s i)),oldBook (s i)))
      (fun i => (selectedMasks (e.read (a i)),e.distance (a i))) T := by
  have w : Budget T := fun i => (aspect_bound _).trans (d i).lit
  let x := fun i => ((((a i).noBook,s i),Slim.indexed (s i)),oldBook (s i))
  have u := Paid.input (F:=F) (a:=x) (T:=T)
  have v := Fixed.var (F:=F) (X:=Launch F × Recovery.Book F)
  have t : Paid F x a T := ((u.fst.fst.fst.pair u.snd).thenFixed
    (Launch.fixed_reload v.fst v.snd) w).congr (fun i => (j i).opened)
  exact t.seq (e.evaluate_both d h)

/-! Copy one scalar alongside the finite masks from the same scope, with the explicit reader tariff. -/
theorem Engine.measured (e : Engine F k δ) (a : I → Launch F) (s : I → Slim.Start F)
    (j : ∀ i, (a i).Stored (s i)) (d : ∀ i, Dimensions (a i) (T i))
    (b : ∀ i, Slim.bookCost (s i).1 ≤ T i) (n : ∀ i, ((a i).span:ℝ)+1 ≤ T i)
    (h : ∀ i, ((e.code.run (a i)).2:ℝ) ≤ C * T i) (Q : I → ℕ) :
    Paced F (fun i => ((a i).noBook,s i)) (fun i => (e.report (a i),e.distance (a i)))
      (fun i => readingCost (T i) (s i)) Q := by
  let x := fun i => ((a i).noBook,s i)
  have w : Budget T := fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (n i)
  have u := Paid.input (F:=F) (a:=x) (T:=T)
  have width : Paid F x (fun i => (a i).span) T :=
    u.fst.thenFixed (Launch.fixed_span Fixed.var) w
  have y := Slim.with_book (measuredSeal F) x s (fun i => (j i).fits) b n u.snd width
    (e.local_both j d h) Q
  have r := Fixed.var (F:=F) (X:=Visible × ℕ)
  exact y.thenFixed ((r.fst.seq fixed_asReadout).pair r.snd)
    (fun i => one_le_mul_of_one_le_of_one_le (w i) (by simp))

theorem Engine.measured_cost (e : Engine F k δ) {N o : I → ℕ}
    (j₀ : 0 < δ) (a : I → Launch F) (s : I → Slim.Start F)
    (j : ∀ i, (a i).Stored (s i)) (d : ∀ i, Dimensions (a i) (T i))
    (b : ∀ i, Slim.bookCost (s i).1 ≤ T i) (n : ∀ i, ((a i).span:ℝ)+1 ≤ T i)
    (p : ∀ i, e.InTime (a i) K (N i) (o i))
    (t : ∀ i, serviceCost k δ (N i) (o i) (a i) ≤ T i) (Q : I → ℕ) :
    Paced F (fun i => ((a i).noBook,s i)) (fun i => (e.report (a i),e.distance (a i)))
      (fun i => readingCost (T i) (s i)) Q := by
  apply e.measured (C:=e.coeff K) a s j d b n _ Q
  exact fun i => le_trans (p i) (mul_le_mul_of_nonneg_left (t i) (e.coeff_nn K j₀))

end

/-! The same geometric limits that pay for the command cover compact setup, the distance test and copy widths. -/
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

theorem Stage.dimensions (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (lim : Limits δ K₀ opt.1 n N N₀ d H r)
    {A₀ : ℝ} (t : 4*(opt.1:ℝ)^12*N₀ ≤ A₀) :
    Dimensions (start c x₀ d r l b.2.2 opt) A₀ ∧
    ((start c x₀ d r l b.2.2 opt).span:ℝ)+1 ≤ A₀ := by
  have y := h.request.legal h.display.lit
  have k : 0 < opt.1^12 := y.pos.trans_le y.rows
  have M : 0 < N₀ := by
    obtain ⟨i,_⟩ := h.request.pos
    exact (Nat.zero_lt_of_lt i.isLt).trans_le lim.rows
  have width₀ : n + 1 ≤ 2*N₀ := by have := lim.large;omega
  have f : (litData x₀.1.1).1.2 + 1 ≤ 2*opt.1^12 := by have := h.request.cap;omega
  have h₁ : (n+1)*((litData x₀.1.1).1.2+1) ≤ 4*opt.1^12*N₀ :=
    (Nat.mul_le_mul width₀ f).trans (by ring_nf;exact le_rfl)
  have h₂ : (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))).1.r *
      spanSize (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))).1.baseInput ≤
      4*opt.1^12*N₀ :=
    (Nat.mul_le_mul y.rows (y.cap.trans lim.large)).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  have h₃ : m+n+r+1 ≤ 4*opt.1^12*N₀ := by
    have : m+n ≤ N₀ := h.display.tags_fit.trans lim.fits
    have := lim.rows
    exact (by omega : m+n+r+1 ≤ 4*N₀).trans
      (Nat.mul_le_mul_right N₀ (Nat.le_mul_of_pos_right _ k))
  refine ⟨⟨le_trans ?_ t,y.pos,le_trans ?_ t⟩,le_trans ?_ t⟩
  · change ((↑(litData x₀.1.1).1.1:ℝ)+1)*((↑(litData x₀.1.1).1.2:ℝ)+1) ≤ _
    rw [h.request.display.view.length]
    exact_mod_cast h₁
  · exact_mod_cast h₂
  rw [h.span]
  exact_mod_cast h₃

end

end NR53.Branched.Rescan.Period.Stock
