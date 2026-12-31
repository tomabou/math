import NR53.TieLabStockSupply

/-! Use changes of real private singles to certify quietness, with the original visible mask retained. -/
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
variable {J₀ V₀ V₁ : Selection m} {j₀ : ℕ}

section
variable {d₀ : Restitch.Slim.Start F}
namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)

include service₀

theorem quiet_at
    (cover : ∀ k, k ∈ E₀ ∨ k ∈ V₀) (ctl : Controlled A₂ V₀)
    (pins : (Stamp.pins root c.virtual).card ≤ opt.1^8)
    (before : Completed A₂ J₁ (chosen r l.2))
    (entry : chosen m l.1 ∩ window m c b = J₁ ∩ window m c b)
    (after₀ : chosen m v.2.1 ∩ window m c b = J₂ ∩ window m c b)
    (leg : Leg k₀ opt.1 opt.2.1 A₂ cost D₂ Z (E₀ ∩ window m c b) J₁ (chosen r l.2)
      J₂ (chosen r v.2.2) (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))))
    (exit₀ : mismatch J₂ Z (E₀ ∩ window m c b) < opt.1^8)
    (drop : (chosen r l.2).card - (chosen r v.2.2).card < opt.1^8) :
    Quiet c root t₁ r l v.2 (opt.1^8) Z (E₀ ∩ window m c b) (V₀ ∩ window m c b) :=
  service₀.source.quiet cover ctl pins entry after₀ before leg.out.basis service₀.subset
    leg.small exit₀ drop

end Served
end

/-! The middle-band ordinary charge is increased only when the actual observed mismatch reaches the threshold. -/
section

variable {d₀ : Restitch.Slim.Start F}

namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)
include service₀

end Served

end

end

/-! The baseline ordinary answer lights no original coordinate of the recovery page. -/
section
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack Recovery Recovery.Book
open Recovery.Extract Substitute.Pool Packing NR53.Interval
variable {F U H : Type} [Field F] [DecidableEq F] {N : ℕ}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer} {b : Argument F}
  {k n : ℕ} {δ : ℝ} {c : Packing.Command F}

theorem initial_flag (v : Extract.Keys (x:=x) (d:=d) b a) (i : Fin N) : flag x.start (selector b i.val) = false := by
  have off (l : ℕ) (e : x.k ≤ l) : x.start.1 l = false := by
    change tab false x.p (fun i => decide (i < x.k)) l = false
    simp [tab,not_lt.mpr e]
  have on (j : ↥(loose x.r x.k)) : x.start.2 j.val.val = true := by
    change tab false x.r (fun i => decide (2*x.k ≤ i)) j.val.val = true
    rw [tab_in _ _ j.val.isLt];exact decide_eq_true (single.mp j.property)
  by_cases z : ∃ j, d.pos j = i
  · obtain ⟨j,rfl⟩ := z
    simp [flag,v.options,off _ (Nat.le_add_right _ _)]
  by_cases f : ∃ j, a.free j = i
  · obtain ⟨j|j,rfl⟩ := f
    · change flag x.start (selector b (pureAt a j).val) = false
      simp [flag,v.pure,off _ (by omega : x.k ≤ x.k+x.a+j.1.val)]
    change flag x.start (selector b (singlesAt a j).val) = false
    simp [flag,v.units,on]
  simp [flag,v.other i (not_exists.mp z) (not_exists.mp f)]

theorem idle_input (v : Extract.Keys (x:=x) (d:=d) b a) (h : Book.root b = true) :
    Book.enter (feed b x.start) = false := by
  rw [Book.enter,root_feed,h,size_feed,sheet_feed]
  simp only [Bool.not_true,Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro f
  obtain ⟨i,u,e⟩ := (flagged_iff _ _).mp f
  rw [use_fill u] at e
  exact Bool.false_ne_true ((initial_flag v ⟨i,u.trans_eq v.size⟩).symm.trans e)

/-! All prepared packets satisfy the idle test when their ordinary part is unchanged. -/
def Idle (c : Packing.Command F) :=
  Book.enter (feed (makeJob c).2.1 (Packing.dispatch c).1.start) = false

theorem packet_idle {x : Board} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H} {S : Set H}
    (h : Packing.Ready x R S) (g : Grid F) (r : Register F) :
    Book.enter (feed (x.packet g r) (x.loom g).start) = false := by
  obtain ⟨o⟩ := h.numbered g
  exact idle_input (h.keys o (x.size_at g r) (x.place_at g r)) (x.root_at g r)

/-! Specializing the certified solver to the idle branch pins down its actual returned mask. -/
theorem idle_top (p : Extract.Machine F k δ) (v : Book.Pair F)
    (e : Book.enter (Book.prepared v) = false) :
    (p.top.run v).1 = Book.blank F := by
  have s : Book.Supported δ p.small 0 0 (Book.size (Book.prepared v)) 0 (Book.prepared v)
      (fun y => y = Book.blank F) := by
    refine ⟨le_rfl,le_rfl,fun _ => rfl,fun t => ?_⟩
    exact (Bool.false_ne_true (e.symm.trans t)).elim
  exact (p.root (a:=v) s).1

theorem idle_machine (p : Extract.Machine F k δ) (h : Allowed (Packing.dispatch c) n)
    (v : Idle c)
    (u : (Packing.dispatch c).1.profit (resolve k (Packing.dispatch c)) = 0) :
    (p.code.run c).1.1.2 = Book.blank F := by
  have y := (from_resolve k (Packing.dispatch c) h.pos).unchanged u
  rw [p.code_run]
  let t := makeJob c
  change (p.reader.run (t.1,t.2.1,Packing.dispatch c)).1.1.2 = _
  rw [p.read_run]
  change (p.core.run (t.2.1,Packing.dispatch c)).1.2 = _
  rw [p.core_run _ _ h]
  apply idle_top
  change Book.enter (feed t.2.1 (resolve k (Packing.dispatch c))) = false
  rw [y]
  exact v

end

/-! A live entrance has all the selectors necessary to certify the idle branch. -/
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

theorem Stage.idle (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d) :
    Idle (order (start c x₀ d r l b.2.2 opt)) := by
  have f := h.request.display.view.length
  subst n
  have y := Packing.ready h.request.display h.request.thin h.request.tips
  exact packet_idle y (litData x₀.1.1).2.2.1 (order (start c x₀ d r l b.2.2 opt)).2.1

/-! A search with zero profit actually emits the blank label mask and zero distance. -/
namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)

include service₀

theorem zero_gain (p : ¬(chosen r v.2.2).card < (chosen r l.2).card) :
    let o := Packing.dispatch (order (start c x₀ d r l b.2.2 opt))
    o.1.profit (resolve k₀ o) = 0 := by
  have y := service₀.profit
  dsimp only at y ⊢
  omega

theorem no_labels (p : ¬(chosen r v.2.2).card < (chosen r l.2).card) :
    (machine.read (start c x₀ d r l b.2.2 opt)).1.2 = Recovery.Book.blank F := by
  have h := service₀.source
  obtain ⟨_,s⟩ := h.image.branches
  have valid := (h.display.loaded (r:=r) (b:=l) (f:=b.2.2) (opt:=opt) s).1
  rw [Engine.read,(machine.use (l:=start c x₀ d r l b.2.2 opt) valid).1]
  exact idle_machine machine.machine (h.request.legal h.display.lit) h.idle (service₀.zero_gain p)

theorem no_distance (p : ¬(chosen r v.2.2).card < (chosen r l.2).card) :
    machine.distance (start c x₀ d r l b.2.2 opt) = 0 := by
  have h := service₀.source
  let o := Packing.dispatch (order (start c x₀ d r l b.2.2 opt))
  have y := (from_resolve k₀ o (h.request.legal h.display.lit).pos).unchanged (service₀.zero_gain p)
  rw [service₀.distance_eq,y,Rack.Loom.length,
    show o.1.set o.1.start = givenPairs o.1.p o.1.k from Rack.given_mask o.1.tray]
  simp [NR53.distance,o]

end Served

end

end NR53.Branched.Rescan.Period.Stock
