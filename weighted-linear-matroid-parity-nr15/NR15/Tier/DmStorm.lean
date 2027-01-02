import NR15.Tier.DlStorm
import NR53.FlipLast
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

variable {ℓ mass₀ T₁ : ℕ} {side₀ : NR15.Flag.Macro.Migrate.EntryData F}

variable {W' : Pivot.Scroller F} {T₂ T₃ : ℕ} {gate : Set (Fin n) → Prop}

variable {g₀ : Cargo.Part F n} {κ κ₁ κ₂ : Replace.Packet F}
  {c₀ c₁ c₂ : Upper (Fin n)} {skip₀ : Set (Fin n) → Prop}

open NR53.Phys.Bands
variable {gate₁ : Set (Fin n) → Prop}

set_option maxHeartbeats 4800000 in
theorem observed (ex : NR15.Exception.Solver.{ug} F)
    (g : NR15.Flag.Macro.Grant t₀ sub d N H R a b₀ t ℓ mass₀ ν flags z V U D p₀ side₀.1 side₀.2.1 side₀.2.2.1
      c r ρ π τ Q A₀ A)
    (w : Seats t₀ S c (rowBits n d))
    (lg : Weave.Anchored N H a c ρ (rowBits n d))
    (old : u₀.now c ρ π (signs (rowBits n d)) log j₀ D₀)
    (s : Scene A' (markedCost w₁ (oldMark p o₀)) dist J ((layout t₀).restrict sub)
      c ρ π τ (signs (rowBits n d)) Q A₀ A (u₀.op D₀) (u₀.charge c π))
    (lim : Tilt.Limit n N H a b₀ M₀)
    (space : 2*(M₀*M₀) ≤ H)
    (md : Margin c z.old (T₁ + 2*t₁))
    (sc : Rail.Scale n d p N H R b₀ t t₁)
    (cap : Capacity n d N H a b₀ M₀ (t+(5*t₁+4)))
    (yes : Checked t₀ c o₀ o₁ Δ) (observe : Observe J (oldMark p o₀) (oldMark p o₁))
    (down : ∀ L U, L ⊆ U → gate U → gate L)
    (free : ∀ L, gate L → mass (Slice.sort N H b₁) (rowBits n d) L ≤ N*b₁ ∧ Disjoint L c.hidden)
    (past : ∀ i ∈ Δ, i ∈ Pinnacle.outside c → Express.due n z.old gate i ≤ t₁)
    (echo : Upper.Kept (Resonant gate₁ Δ (orderTag n z.old).Known) true 0 c ρ π τ (signs (rowBits n d)) Q A₀)
    (closed : ∀ L, gate L → ∀ i ∈ L, i ∈ Δ → localPeer ((layout t₀).restrict sub) c i ∈ Δ)
    (test : ∀ L, gate L → (∃ i ∈ L, i ∈ Δ) → gate₁ L)
    (inv : Tidy.Invoice n z.old ν L₁) (active : ∀ i ∈ Δ, i ∈ Pinnacle.outside c → ν i)
    (dk : Δ.toFinset.card ≤ k₁) (up : b₁ < b₀) (bp : 4 ≤ b₁) (bh : b₁ ≤ H)
    (iss : Uncut.Issuer F) (hs : HotSolves solver) (ev : Even n) (dt : 0 < δ₀) :
    let W := (NR15.Flag.Macro.stationary n d N H a flags z V U D p₀ side₀.1 side₀.2.1 side₀.2.2.1).1
    NR15.Flag.Macro.Static n d N H R a mass₀ (4*(b₀+1)+5+t) ν flags z V D p₀ side₀.1 side₀.2.1 side₀.2.2.1 ∧
    Ready ex solver δ₀ n d p N H a b₀ M₀ R t t₁ b₁ k₁ L₁ W side₀.1 side₀.2.1 side₀.2.2.1 o₀ o₁ ∧
    Landing t₀ A' (markedCost w₁ (oldMark p o₁)) dist u₀ D₀ J S log side₀ j₀ d N H a b₀ M₀ T₁ (2*t₁)
      c r z.old (Pinnacle.skip N H b₁ (rowBits n d) c)
      (rinse n p side₀.1 (settle ex solver n d p N H a b₀ M₀ R t₁ b₁ W side₀.1 side₀.2.1 side₀.2.2.1 o₀ o₁)) := by
  have cap₀ : Accessible n d N H a b₀ M₀ t :=
    ⟨lim,cap.width,cap.rows,by have := cap.depth;omega⟩
  obtain ⟨run,m,w₀,f,z₀,h,r₀,fee,form,size,cost,depth,ticket,listen⟩ :=
    station_with_clock (side₀:=side₀) g w lg old s cap₀ md
  have day₀ := regular_day f space
  have eq : Pinnacle.outside m.shape = Pinnacle.outside c := by rw [Pinnacle.outside,Pinnacle.outside,z₀,h]
  have yes₀ : Checked t₀ m.shape o₀ o₁ Δ := by unfold Checked; rw [eq]; exact yes
  have st := (Needles.straight g.ok.tape g.strong.ripe g.ok.length).1
  have fit : FitsInside c.full A₀ (topForm A A₀) := g.ok.tape.clean.build.surface g.ok.openAt
  have heard := Express.Arc.admit echo st fit g.ok.length closed test down
  obtain ⟨w₁',dv⟩ := listen _ _ _ down (fun L s => (free L s).2) heard
  have e : localPeer ((layout t₀).restrict day₀.seats.sub) m.shape =
      localPeer ((layout t₀).restrict sub) c := by
    funext i; rw [localPeer,localPeer,h]
  have w' : Express.Arc.Gated m.z.old m.fees (topForm m.edge m.op)
      (Express.neighbours (localPeer ((layout t₀).restrict day₀.seats.sub) m.shape)) Δ gate := by
    rw [e,fee,form]; exact w₁'
  have md₁ : Margin m.shape m.chart (2*t₁) := by
    intro l α u
    obtain ⟨i,x,w⟩ := f.margin _ _ u
    exact ⟨i,x,by omega⟩
  obtain ⟨ready,y,hy,fr,zz,hh,rr,count,clock⟩ :=
    restored_landing (side₀:=side₀) day₀ ex (read_day f) lim f.margin f.sorted md₁ size (depth.part
      (by
        have q := cap.depth
        have r := lim.small
        have := Nat.mul_le_mul r r
        omega)) sc cap
      yes₀ observe down (fun L u => by rw [h]; exact free L u)
      (fun i u q => (dv i).trans (past i u (eq ▸ q))) w' (ticket _ inv)
      (fun i u q => active i u (eq ▸ q)) dk up bp bh iss hs ev dt
  refine ⟨run,?_,y,?_,fr,zz.trans z₀,hh.trans h,rr.trans r₀,count,?_⟩
  · change Ready ex solver δ₀ n d p N H a b₀ M₀ R t t₁ b₁ k₁ L₁ m.actual side₀.1 side₀.2.1 side₀.2.2.1 o₀ o₁ at ready
    rwa [w₀] at ready
  · rw [← w₀]; exact hy
  have q : Pinnacle.skip N H b₁ (rowBits n d) m.shape = Pinnacle.skip N H b₁ (rowBits n d) c := by
    funext L;rw [Pinnacle.skip,Pinnacle.skip,h]
  rw [q] at clock
  exact together cost clock
end NR15.Root.Solo.Relaunch
