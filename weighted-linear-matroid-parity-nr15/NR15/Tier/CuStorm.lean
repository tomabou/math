import NR15.Tier.CsStorm
import NR15.Tier.CrStorm
import NR15.Root.MdFrame
import NR53.InitLabPeriodGateOld
import NR15.Flag.RatesQuota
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
universe ug
variable {F : Type} [Field F] [DecidableEq F] {ι : Type ug} {δ₀ : ℝ}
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

variable {solver : Sparse.Input F → Sparse.Stage F} {t₁ b₁ L₁ k₁ : ℕ}
  {ν : Fin n → Prop}
open NR15.Flag.StaticCost


open NR15.Root.Cargo
theorem tray_tilt {κ : Replace.Packet F}
    (u : Pivot.Stored n ζ π (rowBits n d) κ D p₀ (Retie.lit n d))
    (v : Weave.Anchored N H a ζ f (rowBits n d))
    (w : NR15.Flag.Macro.WideDepth n κ N H b₀ d t)
    (e : κ.1 ≤ 10*n) (r : D.1 ≤ 4*d+2)
    (room : Tilt.Limit n N H a b₀ M₀)
    (width : 10*n ≤ N) (rows : 100*d+10 ≤ H*H) (depth : t ≤ M₀*M₀) :
    Tilt.Pack n N H a b₀ M₀ ζ f π (rowBits n d) κ D p₀ (Retie.lit n d) := by
  have h := black n d
  exact ⟨u,room,Retie.lit_bits _ _,v,w.relax depth (by omega),
    e.trans width,by omega,by omega⟩

theorem stow_tilt (e : Shelf.Ok (Rail.next n d z x) ζ r f (actual n x) q (rowBits n d) P₂ A₂ C)
    (h : Tilt.Pack n N H a b₀ M₀ ζ f (actual n x) (rowBits n d)
      (report n d x).1 (report n d x).2.1 (report n d x).2.2 (Retie.lit n d))
    (u : NR15.Root.Match.Lined (rowBits n d)
      (Slice.lowTable (report n d x).1 (Retie.lit n d) N H a (topForm C A₂)) U) :
    Tilt.StoredRoll n N H a b₀ M₀ (Rail.next n d z x) U
      (report n d x).2.1 (report n d x).2.2 ζ r f (actual n x) q (rowBits n d) P₂ A₂ C := by
  refine ⟨e,h,?_⟩
  rw [← Retie.lit_bits n d] at u
  exact u


theorem knownChange (w : Seats t₀ S c (rowBits n d))
    (h : Glass.Access c u₂ h₂ a₂ t₀ π τ (rowBits n d) A)
    (same : ζ.zone = c.zone) (r : Nested.Space ((layout t₀).restrict sub) ζ)
    (outside : ∀ i ∉ ζ.zone, q i = book i)
    (steady : ∀ i ∉ c.zone, book i = π i)
    (h₁ : Spin A₀) (h₂' : Confined A₀ c.zone)
    (h₃ : Spin A₂) (h₄ : Confined A₂ ζ.zone)
    (still : ∀ i ∉ c.zone, (∀ j, topForm A A₀ i j = 0) → ∀ j, topForm C A₂ i j = 0) :
    Glass.Access ζ u₂ h₂ a₂ t₀ book q (rowBits n d) C := by
  have z (i : Fin n) (e : i ∉ c.zone) : i ∉ ζ.zone := by rwa [same]
  have eq (i : Fin n) (e : i ∉ c.zone) : q i = τ i :=
    (outside i (z i e)).trans ((steady i e).trans (h.outside i e).symm)
  refine ⟨⟨same.trans w.cover,r.pairs⟩,outside,?_,?_,?_,h.clear,h.initial,h.marks,h.names⟩
  · rintro i hi
    have e : i ∉ c.zone := by obtain ⟨j,rfl⟩ := hi; exact w.right j
    exact (quiet_iff h₃ h₄ (z i e) C).mp
      (still i e ((quiet_iff h₁ h₂' e A).mpr (h.silent _ hi)))
  · rintro i hi
    have e : i ∉ c.zone := by obtain ⟨j,rfl⟩ := hi; exact w.right j
    exact (eq _ e).trans (h.zero _ hi)
  intro j
  rw [eq _ (w.left j)]
  exact h.even j

variable (t' : Docket ((layout t₀).restrict sub) c (completed r t₀)
    (localPeer ((layout t₀).restrict sub) c) book (signs (rowBits n d)) d x V names flags
    (topForm A A₀) ξ₀ P₀ A₁ B ζ P₁ E q P₂ A₂ C)
include t'

set_option maxHeartbeats 1600000 in
theorem arriveConfig {z₀ : Shelf F} (w : Seats t₀ S c (rowBits n d))
    (ok : Shelf.Ok z₀ c r ρ π τ (rowBits n d) Q E₀ O)
    (id : effective c.zone (completed r t₀) = r)
    (lg : Strong c) (sp : Nested.Space ((layout t₀).restrict sub) c)
    (old : u₀.now c ρ book (signs (rowBits n d)) log j₀ D₀)
    (pay : PayIn c (completed r t₀) book (leafPrice n x))
    (p : Brief.PairRates ((layout t₀).restrict sub) J w₀ (u₀.charge c book))
    (solo' : ∀ j : ↥S, leafPrice n x (((layout t₀).restrict sub).unit j) = -(2*dist.price j.val))
    (rep : Branched.Represents A' J S ((layout t₀).restrict sub) (reads (forestForm A A₀) (u₀.op D₀)))
    {U : Grid F} :
    Cargo.Config t₀ A' w₀ dist u₀ D₀ J S log j₀
      ⟨Rail.next n d z x,U,(report n d x).2.1,(report n d x).2.2,ζ,r,completed r t₀,
      actual n x,q,rowBits n d,P₂,A₂,C⟩ := by
  have z := registered t' ok.tape.clean.build.separate (Lobby.spacious lg ok.leaves)
    (labels w ok id) pay old.2.1
  refine ⟨seats t' w,⟨old.1,z,old.2.2⟩,?_⟩
  have h : History (mates ((layout t₀).restrict sub)) (k+1) c ρ book (signs (rowBits n d))
      (u₀.op D₀) (u₀.charge c book) (u₀.due D₀) := Parent.historic old
  have g := scene t' sp h pay p solo' rfl rep
  have e : blend (.refl _) ζ (u₀.charge c book) (actual n x) = u₀.charge ζ (actual n x) := by
    unfold Parent.charge
    funext i
    by_cases m : i ∈ ζ.hidden
    · rw [blend_hidden m,Function.Embedding.refl_apply,blend_hidden (t'.hidden ▸ m : i ∈ c.hidden),blend_hidden m]
    rw [blend_ordinary m,blend_ordinary m]
  rwa [e] at g

end NR15.Root.Solo.Relaunch
