import NR15.Tier.BsStorm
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

open NR15.Flag.Rail
open NR53.Forest NR53.Branched.Events
open Phase Locations Graph
variable {L : TreeData} {paths : Locations m₀ L.1 (NR53.Forest.count L+1)}
    {φ₀ : Fin (NR53.Forest.count L+1) → ℕ}
    {wv : Mem ℤ} {a₂ : Mem ℕ} {h₂ : Mem F} {u₂ : Addr} {D₂ : Postorder.Split.Table}
    {R₀ : ℕ}

open Prefixes
variable {J₂ : Selection p}

open NR53.Branched.Rescan.Renew
variable {w₁ : Fin p → ℤ} {o₀ o₁ : Mem Bool}


def bumped (v : Addr) (X Y : Mem Bool) (fees : Mem ℤ) : Raise.Input :=
  (v,X,Y,fees)

def oldMark (p : ℕ) (X : Mem Bool) := NR53.Substitute.Pool.chosen p X

def charged (p : ℕ) (a : Raise.Input) (i : Fin n) := (a.fill p).2.2 i.val

def Checked (t₀ : Reprice.Task (Ordinary.Name p S₀) n) (c : Upper (Fin n))
    (X Y : Mem Bool) (Δ : Set (Fin n)) :=
  ∀ i ∈ oldMark p X ∆ oldMark p Y, ∀ b, (layout t₀).leg (i,b) ∈ Δ ∧
    (layout t₀).leg (i,b) ∈ Pinnacle.outside c

variable (day₀ : Day t₀ A' (markedCost w₁ (oldMark p o₀)) dist u₀ D₀ J S log j₀ N H a b₀ M₀
    z V D p₀ c r ρ π τ (rowBits n d) Q A₀ A)
    (bb : Branched.Names (layout t₀) u₂)
local notation "raise₀" => bumped u₂ o₀ o₁ z.fee
include day₀ bb

theorem cost_step (i : Fin n) :
    π i ≤ charged p (raise₀) i ∧ charged p (raise₀) i ≤ π i + 8 ∧
    charged p (raise₀) i % 2 = π i % 2 := by
  have e : Branched.Names (layout t₀) (raise₀).1 := bb
  rw [← day₀.scan.ok.fees i]
  unfold charged
  by_cases h : i ∈ Set.range (layout t₀).leg
  · obtain ⟨⟨j,b⟩,rfl⟩ := h
    rw [Raise.on_leg e]
    change _ ≤ z.fee _ + (raise₀).inc _ ∧ z.fee _ + _ ≤ _ ∧ (z.fee _ + _) % 2 = _
    unfold Raise.Input.inc
    split <;> omega
  rw [Raise.off_legs e h le_rfl]
  change z.fee i.val ≤ z.fee i.val ∧ z.fee i.val ≤ _ ∧ z.fee i.val % 2 = _
  omega

variable (yes : Checked t₀ c o₀ o₁ Δ)
include yes

theorem written (i : Fin n) (h : π i ≠ charged p (raise₀) i) :
    i ∈ Δ ∧ i ∈ Pinnacle.outside c := by
  have e : Branched.Names (layout t₀) (raise₀).1 := bb
  rw [← day₀.scan.ok.fees i] at h
  obtain ⟨x,m,b,rfl⟩ := Raise.changed_leg e h
  exact yes x m b

theorem retained (i : Fin n) (e : i ∈ c.hidden) :
    π i = charged p (raise₀) i := by
  by_contra b
  exact (written day₀ bb yes i b).2.2 e

theorem charge_increment (i : Fin p) (b : Bool) :
    let y := (layout t₀).leg (i,b)
    u₀.charge c (charged p (raise₀)) y = u₀.charge c π y + (raise₀).inc i.val := by
  let y := (layout t₀).leg (i,b)
  have e : Branched.Names (layout t₀) (raise₀).1 := bb
  have k : charged p (raise₀) y = π y + (raise₀).inc i.val :=
    (Raise.on_leg e _ _).trans (congrArg (· + (raise₀).inc i.val) (day₀.scan.ok.fees _))
  change u₀.charge c (charged p (raise₀)) y = u₀.charge c π y + _
  unfold Parent.charge
  by_cases h : y ∈ c.hidden
  · rw [blend_hidden h,blend_hidden h]
    have := retained day₀ bb yes _ h
    omega
  rw [blend_ordinary h,blend_ordinary h,k]

theorem revised (observe : Observe J (oldMark p o₀) (oldMark p o₁)) :
    Ground t₀ day₀.seats.sub A' (markedCost w₁ (oldMark p o₁)) u₀ D₀ J log j₀ N H a z c r ρ π τ d
      Q A₀ A (charged p (raise₀)) := by
  refine ⟨day₀.seats,day₀.scan.ok,day₀.scan.tray.strong,?_,day₀.scene.space,
    Parent.adjust day₀.bound (fun i h => ⟨rfl,retained day₀ bb yes i h,rfl⟩),?_,day₀.scene.real⟩
  · exact day₀.scan.tray.leaves
  intro i
  rw [Raise.fee_shift observe,← day₀.scene.prices.pair i]
  change u₀.charge c (charged p (raise₀)) ((layout t₀).leg (i,false)) +
    u₀.charge c (charged p (raise₀)) ((layout t₀).leg (i,true)) = _
  rw [charge_increment day₀ bb yes,charge_increment day₀ bb yes,add_add_add_comm]
  exact congrArg (_ + ·) (Raise.change_bit (raise₀) i)

omit yes in
theorem steady (j : ↥S) :
    charged p (raise₀) (((layout t₀).restrict day₀.seats.sub).unit j) =
      -(2*dist.price j.val) := by
  let l := (layout t₀).restrict day₀.seats.sub
  have e : Branched.Names l (raise₀).1 := bb.restrict _
  have u : l.unit j ∉ Set.range l.leg := by
    rintro ⟨i,y⟩
    exact l.apart _ _ y
  have r : l.unit j ∉ c.zone := by rwa [day₀.scene.space.cover]
  exact (Raise.off_legs e u le_rfl).trans
    ((day₀.scan.ok.fees _).trans ((day₀.scene.outside _ r).symm.trans (unit_fee day₀ j)))

omit yes in
theorem paired (i : Fin n) (h : i ∈ Pinnacle.outside c) :
    ((raise₀).fill p).2.1 i.val = (((layout t₀).restrict day₀.seats.sub).peer i).val := by
  have e : Branched.Names ((layout t₀).restrict day₀.seats.sub) (raise₀).1 := bb.restrict _
  obtain ⟨⟨j,b⟩,rfl⟩ := (show i ∈ Set.range ((layout t₀).restrict day₀.seats.sub).leg from
    day₀.scene.space.cover ▸ h.1)
  rw [Layout.peer_leg]
  exact (Raise.named e).mate j b

end NR15.Root.Solo.Relaunch
