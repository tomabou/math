import NR53.TieLabStockPiles
import NR53.InitLabPeriodTrim

/-! Projection of the cabinet commutes with truncation to the chosen virtual leaf. -/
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
open Refill
variable {x : Cabinet F} {u : I → Cabinet F} {p : I → Slim.Start F}

theorem thin_reroot (i b d : ℕ) (h : Pile F) :
    reroot i b d (Uncut.thinPile h) = Uncut.thinPile (reroot i b d h) := by
  induction d generalizing h with
  | zero => rw [reroot_zero,reroot_zero,virtualPile,virtualPile,← Uncut.thin_add];rfl
  | succ d ih =>
    rw [reroot_succ,reroot_succ,show Pile.pop (Uncut.thinPile h) = Uncut.thinPile (Pile.pop h)
      from rfl,ih,← Uncut.thin_add]
    rfl

theorem thin_rebuilt (b : Tables) (x : Cabinet F) (i : ℕ) :
    rebuilt b (Uncut.thin x) i = Uncut.thinPile (rebuilt b x i) := by
  rw [rebuilt,rebuilt]
  split
  · exact thin_reroot ..
  rfl

theorem thin_trimmed (n : ℕ) (b : Tables) (x : Cabinet F) :
    trimmed n b (Uncut.thin x) = Uncut.thin (trimmed n b x) := by
  refine Prod.ext rfl ?_
  funext i
  change tab _ n _ i = Uncut.thinPile (tab _ n _ i)
  by_cases h : i < n
  · rw [tab_in _ _ h,tab_in _ _ h]
    exact thin_rebuilt ..
  rw [tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]
  rfl

/-! Produce the complete and projected upper cabinets at period entry, building the sparse tower mapping only once. -/
theorem mapped_trim (n d : I → ℕ) (b : I → Tables) (x : I → Cabinet F)
    (s : I → Slim.Start F)
    (g : ∀ i, Mapped (x i) (s i))
    (c : ∀ i, presentCost (s i) ≤ T i) (f : ∀ i, presentDepth (s i) ≤ Q i)
    (hi : ∀ i, ∀ j < n i, (b i).depths j ≤ 4*d i)
    (w : ∀ i, ((n i):ℝ) * ((4*d i+2:ℕ):ℝ) ≤ T i) :
    Paced F (fun i => (n i,b i,x i,s i))
      (fun i => (trimmed (n i) (b i) (x i),Uncut.thin (trimmed (n i) (b i) (x i)))) T Q := by
  have h : Budget T := fun i => (Fast.time_pos _).trans (c i)
  have u := Paced.input (F:=F) (T:=T) (Q:=Q) (a:=fun i => (n i,b i,x i,s i))
  have y := u.snd.snd.seq (mapped_thin x s g c f)
  have v := u.fst.pair (u.snd.fst.pair u.snd.snd.fst)
  have z := u.fst.pair (u.snd.fst.pair y)
  refine (v.thenPaid (pay_trimmed _ d h hi w)).pair ?_
  exact (z.thenPaid (pay_trimmed _ d h hi w)).congr (fun _ => thin_trimmed ..)

end

/-! The numerical request and advertised output dimensions are those of the same stored entrance. -/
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

theorem Entrance.units (v₀ : Entrance R x₀ g₀ q₀ r l e₀ b.2.2 opt)
    (c : Stock F) (d : ℕ) :
    (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))).1.s = (chosen r l.2).card := by
  have a := Packing.assigned v₀.display v₀.gates v₀.cover v₀.sides v₀.saved
  have f := v₀.display.view.length
  subst n
  have h := Packing.ready v₀.display v₀.thin v₀.tips
  obtain ⟨j,_,_⟩ := h.assignment a.2 (litData x₀.1.1).2.2.1
  let w := Packing.dispatch (order (start c x₀ d r l b.2.2 opt))
  have t := Fintype.card_congr (j.trans w.1.numbering)
  rw [Fintype.card_fin,Fintype.card_coe] at t
  exact t.symm

theorem Stage.delivery_eq (v₀ : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (machine : Engine F k₀ δ) :
    let w := start c x₀ d r l b.2.2 opt
    machine.delivery w (y₀,b,u₀) = cargo opt.1 n m r (noBook c) x₀ y₀ b u₀ l (machine.report w) := by
  dsimp only [Engine.delivery,start]
  rw [v₀.display.tags,v₀.display.size]

/-! In a short query, the interval endpoint is the live-row count of the finite report. -/
namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)

section

include service₀

theorem remaining (b₀ : opt.2.2 = false) :
    Interval.left k₀ (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))) =
      (chosen r v.2.2).card := by
  let z := Packing.dispatch (order (start c x₀ d r l b.2.2 opt))
  have t : (machine.read (start c x₀ d r l b.2.2 opt)).1.1 = invoke k₀ z :=
    service₀.solved.1.trans (of_short (x:=z) b₀).1
  have u : Interval.left k₀ z + 2*z.1.profit (invoke k₀ z) = z.1.s := by
    rw [Interval.left,← t]
    exact service₀.solved.2.1.volume
  have p : (chosen r v.2.2).card + 2*z.1.profit (invoke k₀ z) = (chosen r l.2).card := by
    rw [← (of_short (k:=k₀) (x:=z) b₀).1]
    exact service₀.profit
  exact Nat.add_right_cancel ((u.trans (service₀.source.request.units c d)).trans p.symm)

end

end Served

end

end NR53.Branched.Rescan.Period.Stock
