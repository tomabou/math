import NR15.Tier.BkStorm
import NR15.Root.MdPeriod
import NR53.LapwingTableChange
import NR53.LapwingSitesCut
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Root.Pivot
open NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ₀ : ℝ}
  {n h t m j d d₀ i l k : ℕ} {T : ι → ℝ} {N H a b₀ M₀ Q₀ e₀ : ℕ} [NeZero n]
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR15.Tier.Track NR15.Root.Weave NR53.Branched.Restitch
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Postorder

variable {z : Shelf F} {v ω : Mem Bool}


open NR15.Root.Slice NR15.Root.Mid NR15.Root.Weave NR15.Root.Needles
open NR53.Postorder.Split NR53.Repair.Actual NR53.Wedge.Spin.Deferred.Nested.Cut
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {G : Grid F} {Y : List (Fin n)}
  {r₁ : Fin n → Fin n} {Q₁ : FamilyOut F (Fin n)}
  {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C B : Form F (Fin n → F)} {q : Fin n → ℤ}

open NR53.Recovery NR53.Recovery.Book.Double NR53.Recovery.Mid.Fir NR53.Recovery.Mid.Fir.Fast
open NR53.Recovery.Mid.Fir.Fast.Segments NR53.Contacts NR53.Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {pin : Fin n → Fin n} {R : ℕ} {ξ : Mem ℕ} {live : Mem Bool}

open NR53.Phys.Recording
open scoped symmDiff
variable {p m₀ : ℕ} {S₀ S S' : Selection m₀} {J : Selection p}
  {sub : S ⊆ S₀} {a₀ : Branched.Layout p S n}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {dist : Prices m₀ h} {A' : Mat F m₀ p} {w₀ : Fin p → ℤ}
  {δ : ℤ} {η : Fin n → ℤ}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {i₀ : Fin n}

open NR53.Wedge.Spin.Deferred.Ledger Skew
variable {I : Type} [Fintype I] [DecidableEq I] 
  {u₀ : Parent F I n k (mates (layout t₀))} {D₀ : I → Act F n}
  {log : Binder F} {j₀ : ℕ} {keep : Mem Bool} {answer : Packing.Choice}


open NR53.Repair NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Branched.Restart
open NR15.Flag.Lobby Matrix
variable {F₁ F₂ : Matrix (Fin n) (Fin n) F} {ζ ξ₀ : Upper (Fin n)} {π' : Fin n → ℤ}
    {P₁ P₂ : FamilyOut F (Fin n)} {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {x : Front.Cabinet F} {U : Grid F} {v₀ : Fin n → Fin n → Prop}

open NR53.Phys.Reader NR53.Front.Look
open NR53.Wedge.Spin.Deferred.Mixed NR53.Wedge.Spin.Fold
variable {flags : Mem Bool} {names : Mem ℕ} {f : Fin n → Fin n} {P₀ : FamilyOut F (Fin n)}
  {E₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : Form F (Fin n → F)} {σ : Fin n → ℤ} {α : Spin.Structure (Fin n)}

open NR53.Branched.Rescan.Period.Bound
variable {book : Fin n → ℤ} {V' : Grid F}

variable {z₀ : Shelf F} {g : Pivot.Scroller F}
open NR53.Repair.Actual.Middle.Veil.Pinnacle

open NR15.Spur NR53.Wedge.Spin.Deferred.Ledger.Pack
variable {xs : ι → Scroller F} {N' H' a' b' M' k' : ι → ℕ}
  {ys : ι → Mem ℕ} {live' : ι → Mem Bool}


def small (x : Pivot.Scroller F) (N H a b M : ℕ) :=
  smallData x.1.width N H (b+1) M x.1.old x.2.1 x.2.2 x.1.board.2.1 (Pivot.via x N H a b M)

def full (x : Pivot.Scroller F) (N H a b M : ℕ) :=
  Road.go x.1.width N H a (b+1) M x.1.old x.2.1 x.2.2 x.1.board.2.1 x.1.board.2.2

theorem grids (v : Pivot.Roll n N H a b₀ M₀ z V D p₀ c r ρ π τ (rowBits n d) Q A₀ A) :
    let x := Pivot.wheel z V D p₀
    Express.SmallTable n d N H z.old (topForm A A₀) (small x N H a b₀ M₀) ∧
    NR15.Root.Match.Lined (rowBits n d) (Slice.fullTable z.old (topForm A A₀))
      (full x N H a b₀ M₀) ∧
    Shelf.Seen z (Pivot.view x N H a b₀ M₀) c r ρ π τ (rowBits n d) Q A₀ A := by
  have wz := v.ok.width
  subst n
  have y := v.tray.permit
  have u := y.latter (e:=false) (K:=Spin.physical (forestForm A A₀)) v.lined
  have p := y.toLayout.origin v.ok.values.alt u
  have b := Road.out y v.lined
  have eq : (fun k => ¬Slice.heavy z.width z.old z.board.2.1 (Slice.sort N H H) k) =
      (fun k => ¬Slice.heavy z.width z.old (Retie.lit z.width d) (Slice.sort N H H) k) := by
    change (fun k => ¬big (Slice.sort N H H) (Bands.colors z.width z.board.2.1)
        (Old.area z.width z.old k)) =
      (fun k => ¬big (Slice.sort N H H) (Bands.colors z.width (Retie.lit z.width d))
        (Old.area z.width z.old k))
    rw [v.tray.tint,Retie.lit_bits]
  have tint : (fun i : Fin z.width => z.board.2.1 i.val) = rowBits z.width d := v.tray.tint
  rw [eq,tint] at p
  rw [v.tray.tint] at b
  exact ⟨p,b,v.seen⟩

theorem paid_views (e : 0 < δ₀)
    (v : ∀ i, Filed (xs i) (N' i) (H' i) (a' i) (b' i) (M' i))
    (h : ∀ i, Pivot.budget δ₀ (N' i) (H' i) (M' i) ≤ T i) :
    Paid F (fun i => (xs i,N' i,H' i,a' i,b' i,M' i))
      (fun i => (small (xs i) (N' i) (H' i) (a' i) (b' i) (M' i),Pivot.view (xs i) (N' i) (H' i) (a' i) (b' i) (M' i))) T := by
  let m : ι → Card F := fun i => (xs i,N' i,H' i,a' i,b' i,M' i)
  have z (i) := ((v i).cost δ₀).trans (h i)
  have b : Budget T := fun i => le_trans (area_budget ..) ((demand_small _).trans (z i))
  have q : Fixed F (Pivot.record (F:=F)) := by circuit
  have a := q.paid m b
  have r (i) : Slice.price δ₀ (N' i) (H' i) (M' i) ≤ T i := le_trans (le_max_left _ _) (h i)
  have p := Paid.input (F:=F) (a:=m) (T:=T)
  have g := (a.pair (p.snd.snd.snd.fst.pair ((Fixed.bit false).paid m b))).seq
    ((Shell.paid_open e v (fun i => (xs i).1.board.2.2) (fun _ => false)).mono r)
  exact ((a.fst.pair g).seq ((paid_viewAll e (fun i => (Shell.Qualified.exact (v i))) _).mono r))


theorem paid_rejoin (e : 0 < δ₀)
    (v : ∀ i, Filed (xs i) (N' i) (H' i) (a' i) (b' i) (M' i))
    (h : ∀ i, Pivot.budget δ₀ (N' i) (H' i) (M' i) ≤ T i) :
    Paid F (fun i => (xs i,N' i,H' i,a' i,b' i,M' i))
      (fun i => rejoin (xs i) (N' i) (H' i) (a' i) (b' i) (M' i)) T := by
  let m : ι → Card F := fun i => (xs i,N' i,H' i,a' i,b' i,M' i)
  have z (i) := ((v i).cost δ₀).trans (h i)
  have b : Budget T := fun i => le_trans (area_budget ..) ((demand_small _).trans (z i))
  have q : Fixed F (Pivot.record (F:=F)) := by circuit
  have a := q.paid m b
  have r (i) : Slice.price δ₀ (N' i) (H' i) (M' i) ≤ T i := le_trans (le_max_left _ _) (h i)
  have p := Paid.input (F:=F) (a:=m) (T:=T)
  have g := (a.pair (p.snd.snd.snd.fst.pair ((Fixed.bit true).paid m b))).seq
    ((Road.paid_back e v (fun i => (xs i).1.board.2.2)).mono r)
  have w : Fixed F (fun q : Pivot.Scroller F × Grid F =>
      Pivot.wheel q.1.1 q.2 q.1.2.1 q.1.2.2) := by circuit
  exact (p.fst.pair g).seq (w.paid _ b)

theorem paid_full (e : 0 < δ₀)
    (v : ∀ i, Filed (xs i) (N' i) (H' i) (a' i) (b' i) (M' i))
    (h : ∀ i, Pivot.budget δ₀ (N' i) (H' i) (M' i) ≤ T i) :
    Paid F (fun i => (xs i,N' i,H' i,a' i,b' i,M' i))
      (fun i => full (xs i) (N' i) (H' i) (a' i) (b' i) (M' i)) T := by
  let m : ι → Card F := fun i => (xs i,N' i,H' i,a' i,b' i,M' i)
  have z (i) := ((v i).cost δ₀).trans (h i)
  have b : Budget T := fun i => le_trans (area_budget ..) ((demand_small _).trans (z i))
  have q : Fixed F (Pivot.record (F:=F)) := by circuit
  have a := q.paid m b
  have r (i) : Slice.price δ₀ (N' i) (H' i) (M' i) ≤ T i := le_trans (le_max_left _ _) (h i)
  have p := Paid.input (F:=F) (a:=m) (T:=T)
  exact (a.pair (p.snd.snd.snd.fst.pair ((Fixed.bit false).paid m b))).seq
    ((Road.paid_go e v (fun i => (xs i).1.board.2.2)).mono r)

end NR15.Root.Solo.Relaunch
