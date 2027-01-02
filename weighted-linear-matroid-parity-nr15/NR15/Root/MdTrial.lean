import NR15.Tier.RlRates
import NR15.Root.MdTray
import NR15.Root.MdOriginPaid
import NR15.Tier.QyTrial
import NR15.Tier.QzPaid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pivot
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

def via (x : Scroller F) (N H a b M : ℕ) :=
  Shell.between x.1.width N H a (b+1) M x.1.old x.2.1 x.2.2
    x.1.board.2.1 false x.1.board.2.2

def view (x : Scroller F) (N H a b M : ℕ) :=
  (viewAll x.1.width N H (b+1) M x.1.old x.2.1 x.2.2
    x.1.board.2.1 (via x N H a b M)).2

def dots (x : Scroller F) (N H a b M : ℕ) (ξ : Mem ℕ) : Supply F :=
  ((x.1.width,x.1.old),x.1.board.2.1,ξ,x.1.fee,view x N H a b M)

def textBook (x : Scroller F) :=
  (decorate x.1.width x.1.old x.2.1 x.2.2).columns

def inquiry (x : Scroller F) (N H a b M : ℕ) (ξ : Mem ℕ) (live : Mem Bool) :
    NR53.Recovery.Mid.Fir.Fast.Job F :=
  ((skin (dots x N H a b M ξ),textBook x),live)

structure Interface (n : ℕ) (z : Shelf F) (c : Upper (Fin n))
    (r : Fin n → Fin n) (s : Fin n → Bool) (π τ : Fin n → ℤ) (ξ : Mem ℕ)
    (live : Mem Bool) : Prop where
  name : ∃ pin, (∀ i : Fin n, ξ i.val = (pin i : Fin n).val) ∧
    (∀ i ∈ c.zone, pin i = r i) ∧ Outside c.zone s pin
  external : ∀ i ∉ c.zone, τ i = π i
  mask : ∀ i : Fin n, live i.val = true ↔ i ∈ c.zone

namespace Roll
variable (z₀ : Roll n N H a b₀ M₀ z V D p₀ c r ρ π τ s Q A₀ A)
include z₀
local notation "X₀" => wheel z V D p₀
local notation "U₀" => dots (X₀) N H a b₀ M₀ ξ
local notation "J₀" => inquiry (X₀) N H a b₀ M₀ ξ live

theorem seen : Shelf.Seen z (view (X₀) N H a b₀ M₀) c r ρ π τ s Q A₀ A := by
  have wz := z₀.ok.width
  subst n
  have y := z₀.tray.permit
  have u := y.latter (e:=false) (K:=Spin.physical (forestForm A A₀)) z₀.lined
  have p := y.toLayout.viewAll_ok z₀.ok.values.alt u
  change ContactsAt z.old (Bands.colors z.width z.board.2.1) _ (view (X₀) N H a b₀ M₀) at p
  rw [z₀.tray.tint] at p
  exact ContactsAt.seen z₀.tray.bound.toRaw p z₀.ok

theorem station (h : Interface n z c r s π τ ξ live) :
    Station n (U₀) live c r ρ π τ s Q A₀ A :=
  ⟨z₀.ok.width,z₀.ok.length,z₀.seen.upper,z₀.seen.top,z₀.ok.direct,z₀.ok.openAt,
    z₀.tray.tint,funext z₀.ok.fees,h.name,z₀.ok.scope,z₀.ok.labels,z₀.ok.leaves,
    h.external,h.mask⟩

theorem piles : Uses n z.old (textBook (X₀)) ∧ Bounded (textBook (X₀)) n (D.1+1) := by
  have wz := z₀.ok.width
  subst n
  exact ⟨z₀.tray.bound.used z₀.tray.cpt,z₀.tray.bound.bounded⟩

theorem trialed {solve : Book.Solver F} (h : Interface n z c r s π τ ξ live)
    (e : 0 < δ₀) (ok : Roof.Solves δ₀ solve R) :
    let y := trial solve (J₀)
    Verified (orderTag n z.old) π c.zone s Q A₀ τ A y ∧
      (ends (U₀)).1 ≤ 4*(shade n (U₀)).card + 2 ∧
      Accepted δ₀ solve R (J₀)
        (trialTime δ₀ n z.old.1 (shade n (U₀)).card (D.1+1) (ends (U₀)).1
          (NR53.Recovery.Mid.Fir.labels n y).card) :=
  NR53.Recovery.Mid.Fir.Fast.trialed (z₀.station h) z₀.piles.1 z₀.piles.2
    z₀.tray.cpt e ok

end Roll

end NR15.Root.Pivot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pivot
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

open NR15.Spur NR53.Wedge.Spin.Deferred.Ledger.Pack
abbrev Card (F : Type) := Scroller F × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Slip (F : Type) := Card F × Mem ℕ × Mem Bool
variable {x : Scroller F} {solve : Book.Solver F}

def copy (x : Scroller F) : Needles.Stock F := ((x.1.width,x.1.old),x.2)

def budget (δ : ℝ) (N H M : ℕ) :=
  max (Slice.price δ N H M) ((N:ℝ)+(H*H:ℕ)*Slice.rate N)

def fee (δ : ℝ) (N H M k : ℕ) :=
  max (budget δ N H M) (Rates.rate δ N (H*H) k)

def Filed (x : Scroller F) (N H a b M : ℕ) :=
  Shell.Qualified x.1.width N H a (b+1) M x.1.old x.2.1 x.2.2 x.1.board.2.1

theorem Roll.filed (u₀ : Roll n N H a b₀ M₀ z V D p₀ c r ρ π τ s Q A₀ A) :
    Filed (wheel z V D p₀) N H a b₀ M₀ := by
  have wz := u₀.ok.width
  subst n
  exact ⟨(inferInstance : NeZero z.width),u₀.tray.permit⟩

theorem Filed.cost (h : Filed x N H a b₀ M₀) (δ : ℝ) :
    demand (copy x) ≤ budget δ N H M₀ := by
  obtain ⟨i,y⟩ := h
  apply le_max_of_le_right
  change (x.1.old.1:ℝ)+((x.2.1.1:ℝ)+1)*(((x.1.width:ℝ)+1)*logFactor x.1.old.1) ≤ _
  have r := y.few
  have p : x.2.1.1+1 ≤ H*H := by omega
  have m : (x.2.1.1:ℝ)+1 ≤ (↑(H*H):ℝ) := by exact_mod_cast p
  exact add_le_add (Nat.cast_le.mpr y.slots)
    (mul_le_mul m (mul_le_mul (add_le_add_left (Nat.cast_le.mpr y.toLayout.cols) 1)
      (Nat.cast_le.mpr (logFactor_mono y.slots)) (by positivity) (zero_le_one.trans (one_base _)))
      (by positivity) (by positivity))

def Ready (δ : ℝ) (solve : Book.Solver F) (C : ℕ) (x : Scroller F)
    (N H a b M : ℕ) (ξ : Mem ℕ) (live : Mem Bool) (k : ℕ) :=
  Filed x N H a b M ∧ ∃ t, Accepted δ solve C (inquiry x N H a b M ξ live) t ∧
    t ≤ Rates.rate δ N (H*H) k

theorem Roll.ready (z₀ : Roll n N H a b₀ M₀ z V D p₀ c r ρ π τ s Q A₀ A)
    (h : Interface n z c r s π τ ξ live) (e : 0 < δ₀) (ok : Roof.Solves δ₀ solve R) :
    let x := wheel z V D p₀
    let y := trial solve (inquiry x N H a b₀ M₀ ξ live)
    Ready δ₀ solve R x N H a b₀ M₀ ξ live (NR53.Recovery.Mid.Fir.labels n y).card := by
  obtain ⟨_,t,u⟩ := z₀.trialed h e ok
  let x := wheel z V D p₀
  let v := dots x N H a b₀ M₀ ξ
  have y : (shade n v).card = NR15.Compact.Size z.board.2.1 n := by
    rw [Pivot.rows,Fintype.card_subtype]
    rfl
  have p : Rates.Sizes N (H*H) n z.old.1 (shade n v).card (D.1+1) (ends v).1 := by
    have a := z₀.tray.permit.toLayout
    have d := a.few
    have m := a.room
    change (ends v).1 ≤ 4*(shade n v).card+2 at t
    rw [y] at t ⊢
    exact ⟨by omega,m,a.cols,a.slots,by omega,by omega,t⟩
  exact ⟨z₀.filed,_,u,p.trial e le_rfl⟩

variable {xs : ι → Scroller F} {N' H' a' b' M' k' : ι → ℕ}
  {ys : ι → Mem ℕ} {live' : ι → Mem Bool}

def record (x : Card F) :=
  let z := x.1.1
  let y := x.2
  onlyTicket z.width y.1 y.2.1 (y.2.2.2.1+1) y.2.2.2.2 z.old x.1.2.1 x.1.2.2
    z.board.2.1 z.board.2.2

theorem paid_view (e : 0 < δ₀)
    (v : ∀ i, Filed (xs i) (N' i) (H' i) (a' i) (b' i) (M' i))
    (h : ∀ i, budget δ₀ (N' i) (H' i) (M' i) ≤ T i) :
    Paid F (fun i => (xs i,N' i,H' i,a' i,b' i,M' i))
      (fun i => view (xs i) (N' i) (H' i) (a' i) (b' i) (M' i)) T := by
  let m : ι → Card F := fun i => (xs i,N' i,H' i,a' i,b' i,M' i)
  have z (i) := ((v i).cost δ₀).trans (h i)
  have b : Budget T := fun i => le_trans (area_budget ..) ((demand_small _).trans (z i))
  have q : Fixed F (record (F:=F)) := by circuit
  have a := q.paid m b
  have r (i) : Slice.price δ₀ (N' i) (H' i) (M' i) ≤ T i := le_trans (le_max_left _ _) (h i)
  have p := Paid.input (F:=F) (a:=m) (T:=T)
  have g := (a.pair (p.snd.snd.snd.fst.pair ((Fixed.bit false).paid m b))).seq
    ((Shell.paid_open e v (fun i => (xs i).1.board.2.2) (fun _ => false)).mono r)
  exact ((a.fst.pair g).seq ((paid_viewAll e (fun i => (Shell.Qualified.exact (v i))) _).mono r)).snd

def redraw (x : Slip F × Grid F) : Supply F :=
  ((x.1.1.1.1.width,x.1.1.1.1.old),x.1.1.1.1.board.2.1,x.1.2.1,x.1.1.1.1.fee,x.2)

theorem paid_trial (e : 0 < δ₀)
    (v : ∀ i, Ready δ₀ solve R (xs i) (N' i) (H' i) (a' i) (b' i) (M' i)
      (ys i) (live' i) (k' i)) :
    Paid F (fun i => ((xs i,N' i,H' i,a' i,b' i,M' i),ys i,live' i))
      (fun i => trial solve (inquiry (xs i) (N' i) (H' i) (a' i) (b' i) (M' i)
        (ys i) (live' i))) (fun i => fee δ₀ (N' i) (H' i) (M' i) (k' i)) := by
  let m : ι → Slip F := fun i => ((xs i,N' i,H' i,a' i,b' i,M' i),ys i,live' i)
  let T := fun i => fee δ₀ (N' i) (H' i) (M' i) (k' i)
  have r (i) : budget δ₀ (N' i) (H' i) (M' i) ≤ T i := le_max_left _ _
  have z (i) := ((v i).1.cost δ₀).trans (r i)
  have b : Budget T := fun i => le_trans (area_budget ..) ((demand_small _).trans (z i))
  have p := Paid.input (F:=F) (a:=m) (T:=T)
  have g := p.fst.seq (paid_view e (fun i => (v i).1) r)
  have a : Fixed F (fun x : Slip F × Grid F => skin (redraw x)) := by circuit
  have y := (p.pair g).thenFixed a b
  have f : Fixed F (copy (F:=F)) := by circuit
  have s := (p.fst.fst.thenFixed f b).seq (Needles.paid_stock _ z)
  choose t o w using fun i => (v i).2
  exact ((y.pair s).pair p.snd.snd).seq
    ((NR53.Recovery.Mid.Fir.Fast.paid_trial _ e o).mono fun i => le_max_of_le_right (w i))

end NR15.Root.Pivot
