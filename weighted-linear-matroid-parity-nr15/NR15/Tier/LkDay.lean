import NR15.Tier.LjDay
import NR15.Tier.LiDay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Direct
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
variable {F₁ F₂ : Matrix (Fin n) (Fin n) F} {ξ₀ : Upper (Fin n)} {π' : Fin n → ℤ}
    {P₁ P₂ : FamilyOut F (Fin n)} {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {x : Front.Cabinet F} {U : Grid F} {v₀ : Fin n → Fin n → Prop}

open NR53.Phys.Reader NR53.Front.Look
open NR53.Wedge.Spin.Deferred.Mixed NR53.Wedge.Spin.Fold
variable {flags : Mem Bool} {names : Mem ℕ} {P₀ : FamilyOut F (Fin n)}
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

variable {t₁ : ℕ}
open Prefixes

open NR15.Root.Cargo NR15.Flag.Macro.Migrate NR15.Flag
open NR53.Branched.Rescan.Renew
variable {side : EntryData F} {f v₁ : Part F n} {ν : Fin n → Prop}
  {mask : Mem Bool} {ℓ : ℕ} {ζ : Upper (Fin n)}
  {κ η : Replace.Packet F}

open NR15.Root.Solo.Relaunch
open NR15.Flag.Tail
open NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {o₀ o₁ x₀ x₁ : Mem Bool} {J' : Selection p}

open NR53.Phys.Bands
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable {solver : Sparse.Input F → Sparse.Stage F} {b₁ k₁ mass₀ : ℕ}
  {w₁ : Fin p → ℤ} {u₁ : Cargo.Platform F}
universe ug

open NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR15.Root.Rank
variable {f₁ : Part F n}

open NR15.Stairs
variable {mk₀ : NR15.Chart.Marks F}

variable {p₁ : Pitch} {solver₁ : Book.Solver F} {u₃ : ℕ} {f₂ : Part F n}
  {c₀ : Mem ℕ} {j₁ : ℕ} {Δ₁ : Set (Fin n)}
variable {D₁ : I → Act F n} {log₁ : Binder F} {X : Finset (Fin n)}
variable {ex : NR15.Exception.Solver.{ug} F}

set_option maxHeartbeats 5600000 in
theorem win_tag
    (sz : Size p₁ n p m₀)
    (start : AtStart p₁ u₃ c₀ t₀ A' w₁ dist u₀ D₀ J S log side j₀ f x₀ o₀)
    (ver : Verified (orderTag n f.chart) f.fees f.shape.zone (rowBits n p₁.rows)
      f.offer f.op f.endFee f.edge answer)
    (echo : Upper.Kept (Echoing (↑(NR53.Recovery.Mid.Fir.labels n answer))
      (orderTag n f.chart).Known) true 0 f.shape f.owner f.fees f.endFee
      (signs (rowBits n p₁.rows)) f.offer f.op)
    (ok : answer.1 = true)
    (fee : (4*p₁.a+14)*(24*(NR53.Recovery.Mid.Fir.labels n answer).card+8) ≤ p₁.H*mass₀)
    (tag : Tag t₀ A' J S u₀ D₀ f mk₀)
    (iss : Uncut.Issuer F) (hs : HotSolves solver) (dt : 0 < δ₀) :
    let x := entryAt f log side x₀ o₀
    let k₁ := (NR53.Recovery.Mid.Fir.labels n answer).card
    Charged ex solver δ₀ n p₁.rows p m₀ p₁.N p₁.H p₁.a p₁.b (p₁.width 0) (p₁.far 0+2)
      k₁ mass₀ j₀ x answer ∧
    Forward p₁ u₃ t₀ A' w₁ dist u₀ D₀ J S j₀ f o₀ (success ex solver n p₁.rows p m₀
      p₁.N p₁.H p₁.a p₁.b (p₁.width 0) (p₁.far 0+2) x answer)
      (steps n p₁.rows p m₀ p₁.N p₁.H p₁.a p₁.b (p₁.width 0) x answer) k₁
      (gain ex solver n p₁.rows p m₀ p₁.N p₁.H p₁.a p₁.b (p₁.width 0) (p₁.far 0+2)
        x answer mk₀).2.2 ∧
    k₁ ≤ 2*p₁.rows := by
  have fr := start.1
  have sg := regular_day fr sz.room
  obtain ⟨D',J',S',r',φ,Z,W,q,Q',A₁,C,B,G,t,day₁,ch,cost,sub,lost,eq,ident,_,inside,out,
    change,lgt,shadow,rev,inv,_,signal,sv,pay⟩ := sg.successTagged ver echo ok fee
  let x := entryAt f log side x₀ o₀
  let X := NR53.Recovery.Mid.Fir.labels n answer
  let z := f.z.after answer.2.2 answer.2.1
  let r := f.z.launch answer.2.2 answer.2.1
  let y : Part F n := ⟨z,G,r.notes,r.mapAt,f.shape,r',φ,twist (Z++W) f.fees,q,
    switched (rowBits n p₁.rows) (Z++W),Q',A₁,C⟩
  let y₀ := cleaned y (visibleAt n p x)
  have sep := fr.ready.ok.tape.clean.build.separate
  have read (i : Fin n) : i ∈ X ↔ i ∈ Z := by rw [← List.mem_toFinset,ident]
  have hit : oldMark p (newJ p x answer) = J' := by
    rw [eq]
    exact NR15.Marks.replaced fr.given.names (fun i => (labels_read n answer i).trans (read i))
      fr.ready.ok.virtual start.2.1
  have mk : oldMark p (newO p x answer) = align J' (oldMark p o₀) (Tail.changed J J') :=
    nextO_eq start.2.1 hit _
  obtain ⟨yes,obs⟩ := watch (Δ := (↑X)) fr.given.space sep change inside
    (fun i => (read i).symm) (by simpa only [NR15.Marks.undo eq] using mk)
  have c := count_delta _ fr.given.space sep sg.bound inside change ch ident eq
  have long : y.chart.1 ≤ 10*n := shadow.1 ▸ count fr.ready
  obtain ⟨w,off,sig⟩ := close (f:=y) (Δ:=(X : Set (Fin n))) day₁ fr.given.initial fr.given.marks fr.given.names
    sz.lim long (fr.sorted.same shadow.1 (fun i h => (shadow.2 i h).area))
    (d:=p₁.rows) (Z:=Z) (W:=W) rfl out read (labels_read n answer) inv (by exact signal)
  have pass : Travel p₁ (Equiv.refl _) f y₀ 0 0 := by
    unfold Stairs.Travel
    rw [fr.check]
    exact day_passage rev shadow sep change out
  have l : lights y₀.bits = p₁.rows := lgt.trans (count_rows n p₁.rows sz.rows)
  have tg : Tag t₀ A' J' S' u₀ D' y mk₀ :=
    ⟨exposed fr.given.space tag.face eq out rfl (by rw [fr.check]),sv _ tag.saved⟩
  have ty : Tag t₀ A' J' S' u₀ D' y₀ mk₀ := tag_clean day₁ tg
  obtain ⟨t₁,h⟩ := turn_tag (ex:=ex) sz start w off sig inv pass yes obs ch cost sub lost hit mk
    l c fee ty (agreement eq) iss hs dt
  have r₀ : receiptAt p₁.N p₁.H p₁.a (p₁.width 0) x answer =
      (wheel z G r.notes r.mapAt,t) := process_eq _ _ pay
  dsimp only [Charged,success,steps,gain,delivered]
  rw [show entryAt f log side x₀ o₀ = x from rfl,r₀]
  exact ⟨⟨pay,t₁⟩,h,count_shifts (θ:=y₀.bits) (Z:=Z) (W:=W) rfl ident l⟩

end NR15.Root.Solo.Direct


