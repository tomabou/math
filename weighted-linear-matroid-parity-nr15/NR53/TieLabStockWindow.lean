import NR53.TieLabStockLarge
import NR53.RescanPrivate

/-! Both ordinary exponents use one common deterministic engine and one rate on the actual call. -/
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

theorem Engine.rated_run (e : Engine F k δ) {N j : I → ℕ}
    (j₀ : 0 < δ) (a : I → Launch F) (s : I → Slim.Start F)
    (q : ∀ i, Rated e (a i) (s i) K (N i) (j i)) (Q : I → ℕ) :
    Paced F (fun i => ((a i).noBook,s i)) (fun i => (e.report (a i),e.distance (a i)))
      (fun i => searchCost k δ (N i) (j i) (Packing.dispatch (order (a i)))) Q := by
  choose o h b using q
  exact (e.charge_run j₀ a s h Q).mono (fun i => measured_upper (b i))

end

/-! The saved first leg detects every real role. Ghost coordinates always lie outside this set. -/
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

def window (m : ℕ) (c : Stock F) (b : Addr) :=
  (univ : Selection m).filter (fun i => c.virtual (b.1 i.val) = false)

theorem in_window {i : Fin m} : i ∈ window m c b ↔ c.virtual (b.1 i.val) = false := by
  simp only [window,mem_filter,mem_univ,true_and]

theorem Stage.shown (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    {i : Fin n} {k : Fin m} (e : t₁.role i = some k) :
    k ∈ window m c b := by
  obtain ⟨a,names⟩ := h.locate
  obtain ⟨sh,ln,y⟩ := h.image.casting
  have t : Mark.legs a k = part root i :=
    (Mark.place_real (u:=u₀) names k).symm.trans (y.realAtom i k e)
  have f : a.leg (k,false) ∈ Mark.legs a k := Mark.in_legs.mpr ⟨_,rfl⟩
  rw [t] at f
  have p : root (a.leg (k,false)) = i := f
  have m₁ : c.virtual (a.leg (k,false)).val = c.virtual (root (a.leg (k,false))).val :=
    y.marks _
  rw [in_window,names.tip,m₁,p]
  exact Bool.eq_false_iff.mpr (y.real _ _ e)

theorem Stage.shown_cover (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (cover : ∀ k, k ∈ E₀ ∨ k ∈ V₀) :
    ∀ i k, t₁.role i = some k →
      k ∈ E₀ ∩ window m c b ∨ k ∈ V₀ ∩ window m c b := by
  intro i k e
  exact (cover k).imp (fun y => mem_inter.mpr ⟨y,h.shown e⟩)
    (fun y => mem_inter.mpr ⟨y,h.shown e⟩)

end

end NR53.Branched.Rescan.Period.Stock
