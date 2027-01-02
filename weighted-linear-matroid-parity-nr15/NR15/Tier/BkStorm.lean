import NR15.Tier.BjStorm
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


def rejoin (x : Pivot.Scroller F) (N H a b M : ℕ) : Pivot.Scroller F :=
  Pivot.wheel x.1 (Road.back x.1.width N H a (b+1) M x.1.old x.2.1 x.2.2 x.1.board.2.1
    x.1.board.2.2) x.2.1 x.2.2

structure Ground (t₀ : Reprice.Task (Ordinary.Name p S₀) n) (sub : S ⊆ S₀)
    (A' : Mat F m₀ p) (w₀ : Fin p → ℤ)
    (u₀ : Parent F I n k (mates (layout t₀))) (D₀ : I → Act F n)
    (J : Selection p) (log : Binder F) (j₀ N H a : ℕ)
    (z : Shelf F) (c : Upper (Fin n)) (r ρ : Fin n → Fin n) (π τ : Fin n → ℤ) (d : ℕ)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Form F (Fin n → F)) (book : Fin n → ℤ) : Prop where
  seats : Seats t₀ S c (rowBits n d)
  ok : Shelf.Ok z c r ρ π τ (rowBits n d) Q A₀ A
  strong : Strong c
  leaves : Weave.Anchored N H a c ρ (rowBits n d)
  space : Nested.Space ((layout t₀).restrict sub) c
  old : u₀.now c ρ book (signs (rowBits n d)) log j₀ D₀
  pair : Brief.PairRates ((layout t₀).restrict sub) J w₀ (u₀.charge c book)
  real : Branched.Represents A' J S ((layout t₀).restrict sub) (reads (forestForm A A₀) (u₀.op D₀))

def Arrival (t₀ : Reprice.Task (Ordinary.Name p S₀) n)
    (A' : Mat F m₀ p) (w₀ : Fin p → ℤ) (dist : Prices m₀ h)
    (u₀ : Parent F I n k (mates (layout t₀))) (D₀ : I → Act F n)
    (J : Selection p) (S : Selection m₀) (log : Binder F) (j₀ N H a b₀ M₀ : ℕ)
    (c : Upper (Fin n)) (r : Fin n → Fin n) (d : ℕ) (g : Pivot.Scroller F) :=
  ∃ z V D p₀ ζ π τ Q A₀ A, g = Pivot.wheel z V D p₀ ∧
    Day t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀ z V D p₀ ζ r (completed r t₀) π τ
      (rowBits n d) Q A₀ A ∧ ζ.zone = c.zone ∧ ζ.hidden = c.hidden ∧
      NR15.Canopy.Sorted n z.old ∧ z.old.1 ≤ 10*n

structure Capacity (n d N H a b M t : ℕ) : Prop where
  room : Pivot.Space n N H a b M
  width : 10*n ≤ N
  rows : 100*d+10 ≤ H*H
  depth : t ≤ M*M

set_option maxHeartbeats 1800000 in
theorem rail (src : Ground t₀ sub A' w₀ u₀ D₀ J log j₀ N H a z₀ c r ρ π τ d Q E₀ O book)
    (u : Rail.Recovered t₀ sub d N H b₀ t z c r book A₀ A x U
      ξ₀ P₀ A₁ B ζ P₁ E q P₂ A₂ C)
    (pay : PayIn c (completed r t₀) book (leafPrice n x))
    (solo' : ∀ j : ↥S, leafPrice n x (((layout t₀).restrict sub).unit j) = -(2*dist.price j.val))
    (rep : Branched.Represents A' J S ((layout t₀).restrict sub) (reads (forestForm A A₀) (u₀.op D₀)))
    (v : Capacity n d N H a b₀ M₀ t) :
    let out := (Pivot.wheel (Rail.next n d z x) U (report n d x).2.1 (report n d x).2.2)
    Pivot.Filed out N H a b₀ M₀ ∧
    Arrival t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀ c r d (rejoin out N H a b₀ M₀) := by
  have lab := labels src.seats src.ok u.identity
  have tr := tray u.stored (anchor u.docket lab src.leaves) u.tally u.count u.runs
    v.room v.width v.rows v.depth
  have g := roll u.ok tr u.grid
  have h := day u.docket src.seats src.ok u.identity src.strong src.space src.old pay
    src.pair solo' rep g
  exact ⟨⟨‹NeZero n›,tr.permit⟩,Rail.next n d z x, back n d N H a b₀ M₀ x U,
    (report n d x).2.1,(report n d x).2.2,ζ,actual n x,q,P₂,A₂,C,rfl,h,u.docket.same,u.docket.hidden,
    u.sorted,u.count⟩


set_option maxHeartbeats 1800000 in
theorem station (src : Ground t₀ sub A' w₀ u₀ D₀ J log j₀ N H a z₀ c r ρ π τ d Q E₀ O book)
    (u : NR15.Flag.Macro.Recovered t₀ sub d N H a b₀ t z c r book A₀ A x U
      ξ₀ P₀ A₁ B ζ P₁ E q P₂ A₂ C)
    (pay : PayIn c (completed r t₀) book (leafPrice n x))
    (solo' : ∀ j : ↥S, leafPrice n x (((layout t₀).restrict sub).unit j) = -(2*dist.price j.val))
    (rep : Branched.Represents A' J S ((layout t₀).restrict sub) (reads (forestForm A A₀) (u₀.op D₀)))
    (v : Capacity n d N H a b₀ M₀ t) :
    Arrival t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀ c r d (Pivot.wheel (Rail.next n d z x) U (report n d x).2.1 (report n d x).2.2) := by
  have lab := labels src.seats src.ok u.identity
  have tr := tray u.stored (anchor u.docket lab src.leaves) (u.tally.part
    (by have x := v.room.depth; have y := v.depth; exact (show t < H by omega).trans_le (Nat.le_mul_of_pos_left _ (by omega : 0 < H)))) u.count u.runs
    v.room v.width v.rows v.depth
  have g := stow u.ok tr u.grid
  have h := day u.docket src.seats src.ok u.identity src.strong src.space src.old pay
    src.pair solo' rep g
  exact ⟨Rail.next n d z x, U,
    (report n d x).2.1,(report n d x).2.2,ζ,actual n x,q,P₂,A₂,C,rfl,h,u.docket.same,u.docket.hidden,
    u.sorted,u.count⟩

theorem quiet (v : Block (Pinnacle.outside c) F₁) : QuietOn c.hidden F₁ :=
  fun _ h _ => ⟨v.outer (.inl (fun p => p.2 h)),v.outer (.inr (fun p => p.2 h))⟩

set_option maxHeartbeats 2000000 in
theorem repriced {y₀ : Refit.Return F}
    (src : Ground t₀ sub A' w₀ u₀ D₀ J log j₀ N H a z₀ c r ρ π τ d Q E₀ O book)
    (v : Capacity n d N H a b₀ M₀ t)
    (solo' : ∀ j : ↥S, book (((layout t₀).restrict sub).unit j) = -(2*dist.price j.val))
    (u : Express.Renewed t₀ sub d N H b₀ t z₀ c r book (topForm O E₀) y₀) :
    Pivot.Filed y₀.1 N H a b₀ M₀ ∧
    Arrival t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀ c r d (rejoin y₀.1 N H a b₀ M₀) := by
  obtain ⟨G,unit,block,x,U,rfl,⟨pay,out⟩,_,_,_,A,_,_,_,_,_,_,_,eq,b⟩ := u
  have h : History (mates ((layout t₀).restrict sub)) (k+1) c ρ book (signs (rowBits n d))
      (u₀.op D₀) (u₀.charge c book) (u₀.due D₀) := Parent.historic src.old
  refine rail src b pay ?_ (real h unit (quiet block) eq src.real) v
  intro j
  have k : ((layout t₀).restrict sub).unit j ∉ c.zone := by
    rw [src.space.cover]
    rintro ⟨i,z⟩
    exact ((layout t₀).restrict sub).apart _ _ z
  exact (out _ k).trans (solo' j)

end NR15.Root.Solo.Relaunch
