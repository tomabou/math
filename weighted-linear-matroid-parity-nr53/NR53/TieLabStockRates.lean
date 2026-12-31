import NR53.TieLabStockDimensions

/-! Identify the exported scalar with the ordinary length entering the interval estimate. -/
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
namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)

include service₀

theorem distance_eq :
    let w := start c x₀ d r l b.2.2 opt
    let o := Packing.dispatch (order w)
    machine.distance w = o.1.length (resolve k₀ o) := by
  dsimp only [Engine.distance,Stock.distance]
  rw [service₀.solved.1]

theorem distance_short (z : opt.2.2 = false) :
    let w := start c x₀ d r l b.2.2 opt
    let o := Packing.dispatch (order w)
    machine.distance w = o.1.length (invoke k₀ o) := by
  dsimp only
  rw [service₀.distance_eq,(of_short z).1]

end Served
end

/-! Form the reversal input directly from the exported masks and keep the endpoint and scalar for later tests. -/
section
open Front Phys Packing Ordinary Restitch Recovery.Extract Substitute.Pool
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {a : I → Launch F} {s : I → Slim.Start F}

theorem Engine.carry (e : Engine F k δ) (a : I → Launch F) (y : I → Context F) :
    Paced F (fun i => (((a i).noBook,Uncut.thin (a i).1.1.2,y i),e.report (a i),e.distance (a i)))
      (fun i => ((e.delivery (a i) (y i)).fromCabinet,(e.report (a i)).2,e.distance (a i))) T Q := by
  have t := Paced.input (F:=F) (T:=T) (Q:=Q) (a:=fun i =>
    (((a i).noBook,Uncut.thin (a i).1.1.2,y i),e.report (a i),e.distance (a i)))
  have v := t.fst.fst
  have x := v.fst.fst.fst
  have z := x.fst.fst.pair (v.snd.fst.fst.pair v.snd.snd.fst)
  exact (z.pair ((x.pair t.fst.snd.fst).pair
    (t.fst.snd.snd.pair (v.snd.fst.snd.fst.pair t.snd.fst)))).pair (t.snd.fst.snd.pair t.snd.snd)

theorem Engine.exchange (e : Engine F k δ) (a : I → Launch F) (s : I → Slim.Start F)
    (y : I → Context F) (h : Paced F (fun i => ((a i).noBook,s i))
      (fun i => (e.report (a i),e.distance (a i))) T Q) :
    Paced F (fun i => (((a i).noBook,s i),Uncut.thin (a i).1.1.2,y i))
      (fun i => ((e.delivery (a i) (y i)).fromCabinet,(e.report (a i)).2,e.distance (a i))) T Q := by
  have t := Paced.input (F:=F) (T:=T) (Q:=Q)
    (a:=fun i => (((a i).noBook,s i),Uncut.thin (a i).1.1.2,y i))
  exact ((t.fst.fst.pair t.snd).pair (t.fst.seq h)).seq (e.carry a y)

/-! The logarithms in the ordinary rate also cover the construction of the paged book. -/
def measuredCost (k : ℕ) (δ : ℝ) (N o : ℕ) (w : Launch F) :=
  serviceCost k δ N o w * logFactor N

theorem service_nonneg (k : ℕ) (δ : ℝ) (N o : ℕ) (w : Launch F) :
    0 ≤ serviceCost k δ N o w := by
  unfold serviceCost NR53.Interval.rate Ordinary.Route.multiplier
  positivity

theorem service_covers (k : ℕ) (j : 0 < δ) (N : ℕ) (v : 12 ≤ o)
    (u : 0 < w.2.2.1) :
    499*(w.2.2.1:ℝ)^12*N*(logFactor N:ℝ)^2 ≤ 499*serviceCost k δ N o w := by
  have p : (w.2.2.1:ℝ)^12 ≤ (Packing.work k o (order w):ℝ) := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr ((Nat.pow_le_pow_right u v).trans (Nat.le_add_left _ _))
  have a : 1 ≤ ((↑(w.2.2.1^12):ℝ)^δ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (pow_pos u 12)) j.le
  have b : (N:ℝ)*(logFactor N:ℝ)^2 ≤ NR53.Interval.rate δ w.2.2.1 N :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) a) (by positivity)
  unfold serviceCost
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul p b (by positivity) (by positivity)) (by norm_num)

theorem service_small (k : ℕ) (j : 0 < δ) (N : ℕ) (v : 12 ≤ o)
    (u : 0 < w.2.2.1) :
    4*(w.2.2.1:ℝ)^12*N ≤ 499*serviceCost k δ N o w := by
  have a : 1 ≤ (logFactor N:ℝ)^2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos N))
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 499) (by positivity)) (by positivity)).trans
      ((le_mul_of_one_le_right (by positivity) a).trans (service_covers k j N v u))

theorem measured_bound (h : Slim.tariff z.1 ≤ 17*logFactor N) :
    readingCost (499*serviceCost k δ N o w) z ≤ (↑(8982:ℕ):ℝ)*measuredCost k δ N o w := by
  have a : 1+(Slim.tariff z.1:ℝ) ≤ 18*logFactor N := by
    exact_mod_cast (by have := logFactor_pos N;omega : 1+Slim.tariff z.1 ≤ 18*logFactor N)
  have := service_nonneg k δ N o w
  unfold readingCost measuredCost
  exact (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq (by norm_num;ring)

/-! Package the paid dimensions and storage estimates supplied by a single exposed stage. -/
structure Quoted (e : Engine F k δ) (w : Launch F) (z : Slim.Start F) (K N o : ℕ) : Prop where
  stored : w.Stored z
  bill : e.InTime w K N o
  dimensions : Dimensions w (499*serviceCost k δ N o w)
  book : Slim.bookCost z.1 ≤ 499*serviceCost k δ N o w
  span : (w.span:ℝ)+1 ≤ 499*serviceCost k δ N o w
  tariff : Slim.tariff z.1 ≤ 17*logFactor N

end

/-! Run the measured command for the ordinary charge times one page access logarithm. -/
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

set_option maxHeartbeats 550000 in
theorem Stage.quote (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    {o : ℕ} {s : Restitch.Slim.Start F}
    (lim : Limits δ K₀ opt.1 n N N₀ d H r) (de : 0 < δ) (v : 12 ≤ o)
    (j : (start c x₀ d r l b.2.2 opt).Stored s)
    (bill : machine.InTime (start c x₀ d r l b.2.2 opt) K₀ N₀ o)
    (book : Restitch.Slim.bookCost s.1 ≤ 499*(opt.1:ℝ)^12*N₀*(logFactor N₀:ℝ)^2)
    (tariff : Restitch.Slim.tariff s.1 ≤ 17*logFactor N₀) :
    Quoted machine (start c x₀ d r l b.2.2 opt) s K₀ N₀ o := by
  let w := start c x₀ d r l b.2.2 opt
  have x := h.request.legal h.display.lit
  have u : 0 < w.2.2.1 := pos_scale (x:=Packing.dispatch (order w)) x.pos x.rows
  have bounds := h.dimensions lim (service_small (w:=w) k₀ de N₀ v u)
  exact ⟨j,bill,bounds.1,book.trans (service_covers (w:=w) k₀ de N₀ v u),bounds.2,tariff⟩

end

/-! Unify ordinary service exponents at the execution boundary. -/
section
open Front Phys Packing Ordinary Restitch Recovery.Extract Substitute.Pool
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {a : I → Launch F} {s : I → Slim.Start F}

theorem Engine.charge_run (e : Engine F k δ) {N o : I → ℕ}
    (j₀ : 0 < δ) (a : I → Launch F) (s : I → Slim.Start F)
    (q : ∀ i, Quoted e (a i) (s i) K (N i) (o i)) (Q : I → ℕ) :
    Paced F (fun i => ((a i).noBook,s i)) (fun i => (e.report (a i),e.distance (a i)))
      (fun i => measuredCost k δ (N i) (o i) (a i)) Q := by
  have y := e.measured_cost (T:=fun i => 499*serviceCost k δ (N i) (o i) (a i))
    j₀ a s (fun i => (q i).stored) (fun i => (q i).dimensions)
    (fun i => (q i).book) (fun i => (q i).span) (fun i => (q i).bill)
    (fun i => le_mul_of_one_le_left (service_nonneg ..) (by norm_num)) Q
  exact y.grow 8982 (fun i => measured_bound (q i).tariff)

end

/-! The recorded masks may be on an exposed cabinet. The leg itself uses the actual basis on both sides. -/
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
namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)

section

include service₀

theorem leg_at (b₀ : opt.2.2 = false) (active : opt.1^5 ≤ opt.2.1)
    (cap : (chosen r l.2).card ≤ opt.2.1)
    (small : mismatch J₁ Z E₀ < opt.1^8)
    (rad : Radius A₂ cost D₂ J₁ (chosen r l.2)
      (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))).1 E₀ (opt.1^8))
    (out : Tight A₂ cost D₂ J₁ (chosen r l.2) J₂ (chosen r v.2.2)) :
    Leg k₀ opt.1 opt.2.1 A₂ cost D₂ Z E₀ J₁ (chosen r l.2)
      J₂ (chosen r v.2.2) (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))) := by
  have h := service₀.source
  refine ⟨?_,active,h.request.units c d,cap,(h.request.legal h.display.lit).pos,
    small,rad,out,service₀.remaining b₀⟩
  change opt = _
  rw [← b₀]

theorem gain_at (b₀ : opt.2.2 = false) :
    let o := Packing.dispatch (order (start c x₀ d r l b.2.2 opt))
    (chosen r v.2.2).card + 2*o.1.profit (invoke k₀ o) = (chosen r l.2).card := by
  dsimp only
  rw [← (of_short b₀).1]
  exact service₀.profit

end

/-! Use the true endpoint in the overshoot estimate, independently of the dormant coordinates of the masks. -/
section

include service₀

theorem distance_quiet (leg : Leg k₀ opt.1 opt.2.1 A₂ cost D₂ Z E₀ J₁ (chosen r l.2)
      J₂ (chosen r v.2.2) (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))))
    (exit₀ : mismatch J₂ Z E₀ < opt.1^8)
    (drop₀ : (chosen r l.2).card - (chosen r v.2.2).card < opt.1^8)
    (kp : 32 ≤ k₀) :
    machine.distance (start c x₀ d r l b.2.2 opt) ≤ 4*k₀*opt.1^8 := by
  have sm : opt.2.2 = false := congrArg (fun a => a.2.2) leg.same
  rw [service₀.distance_short sm,mul_assoc]
  have a := leg.overshoot kp
  rw [NR53.Interval.pay] at a
  have b₁ := Nat.mul_le_mul_right (opt.1^8) kp
  unfold exceed at a
  split_ifs at a <;> omega

end

/-! A quiet leg is paid at exponent fourteen even when the recorded pair masks hide full subtrees. -/
section

include service₀

theorem narrow_at (leg : Leg k₀ opt.1 opt.2.1 A₂ cost D₂ Z E₀ J₁ (chosen r l.2)
      J₂ (chosen r v.2.2) (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))))
    (exit₀ : mismatch J₂ Z E₀ < opt.1^8)
    (j : Quiet c root t₁ r l v.2 (opt.1^8) Z E₀ E₁)
    (lim : Limits δ K₀ opt.1 n N N₀ d H r)
    (p : 0 < opt.1) (de : 0 < δ) (kp : 32 ≤ k₀) (g : 12*k₀ ≤ K₀) :
    machine.InTime (start c x₀ d r l b.2.2 opt) K₀ N₀ 14 := by
  have h := service₀.source
  obtain ⟨pieces,y⟩ := h.image.branches
  apply Engine.total (i₁:=8) (t₀:=10) (o:=14) h.display y lim h.request p de
    (by decide) (by norm_num) (by decide) le_rfl service₀.bill
  have u := service₀.distance_quiet leg exit₀ j.drop kp
  have t := h.watched service₀.multiple service₀.solved (service₀.visible.quiet j)
  exact Counts.tiny (k₀:=4*k₀) u (by omega) (t.trans (Nat.mul_le_mul_right _ (by omega)))

end

end Served
end

/-! Outside the middle band, the ordinary fee pays for every broad dispatch. -/
section
open Front Phys Packing Ordinary Restitch Recovery.Extract Substitute.Pool
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {a : I → Launch F} {s : I → Slim.Start F}
open NR53.Interval
variable {b : Packing.Command F} {x : NR53.Interval.Request F} {g u t j : ℕ}

def InMiddle (a : ℕ × ℕ × Bool) := a.2.2 = false ∧ a.1^5 ≤ a.2.1 ∧ a.2.1 ≤ a.1^8

theorem outside_cost (u₀ : 0 < x.2.1) (h : ¬InMiddle x.2) :
    x.2.1^15 ≤ fee k x := by
  unfold fee amount
  split
  · exact Nat.pow_le_pow_right u₀ (by decide)
  rename_i n
  split
  · exact Nat.pow_le_pow_right u₀ (by decide)
  rename_i y
  split
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rename_i z
  exact (h ⟨Bool.eq_false_iff.mpr n,not_lt.mp z,not_lt.mp y⟩).elim

theorem middle_cost (h : InMiddle x.2) :
    fee k x = x.2.1^14+x.1.profit (invoke k x)*x.2.1^12 := by
  simp only [fee,amount,h.1,Bool.false_eq_true,ite_false,not_lt.mpr h.2.2,not_lt.mpr h.2.1,mid]

theorem short_cost (u₀ : 0 < x.2.1) : x.2.1^14 ≤ fee k x := by
  by_cases h : InMiddle x.2
  · rw [middle_cost h]
    exact Nat.le_add_right _ _
  exact (Nat.pow_le_pow_right u₀ (by decide : 14 ≤ 15)).trans (outside_cost u₀ h)

end

end NR53.Branched.Rescan.Period.Stock
