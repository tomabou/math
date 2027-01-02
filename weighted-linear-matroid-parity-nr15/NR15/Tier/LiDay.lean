import NR15.Tier.LaDay
import NR15.Flag.PacketDay
import NR15.Root.MdSession
import NR15.Tier.KaDay
import NR15.Tier.IrLight
import NR15.Root.MdOpenDepart
import NR15.Flag.MZTiming
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo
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


namespace Day
variable (g : Day t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀ z V D p₀ c r ρ π τ s Q A₀ A)
include g

set_option maxHeartbeats 2000000 in
theorem successTagged {packet : ℕ} (ver : Verified (orderTag n z.old) π c.zone s Q A₀ τ A answer)
    (echo : Upper.Kept (Echoing (↑(NR53.Recovery.Mid.Fir.labels n answer))
      (orderTag n z.old).Known) true 0 c ρ π τ (signs s) Q A₀)
    (win : answer.1 = true)
    (bill : (4*a+14)*(24*(NR53.Recovery.Mid.Fir.labels n answer).card+8) ≤ H*packet) :
    let X := NR53.Recovery.Mid.Fir.labels n answer
    let v := answer.2.2
    let ω := answer.2.1
    let z' := z.after v ω
    let x := z.launch v ω
    ∃ (D' : I → Act F n), ∃ J' S' r' φ Z W q Q' A₁ C B G t,
      Day t₀ A' w₀ dist u₀ D' J' S' (Binder.modify (log,z'.owner,t)) (j₀+1)
        N H a b₀ M₀ z' G x.notes x.mapAt
        c r' φ (twist (Z++W) π) q (switched s (Z++W)) Q' A₁ C ∧
      Change (.refl _) u₀.base D₀ D' B Z ∧
      account w₀ dist J' S' (u₀.due D') = account w₀ dist J S (u₀.due D₀) ∧
      S' ⊆ S ∧ S'.card + 2 = S.card ∧
      J' = J ∆ project (layout t₀) c Z ∧
      Z.toFinset = X ∧ Z.Nodup ∧ (∀ i ∈ Z, i ∈ c.zone) ∧ (∀ i ∈ W, i ∉ c.zone) ∧ c.Changed ρ φ Z ∧
      Fintype.card {i // switched s (Z++W) i = true} = Fintype.card {i // s i = true} ∧
      Weave.Shadow s z.old (switched s (Z++W)) z'.old ∧
      Regraded (orderTag n z.old) (orderTag n z'.old) 1 π (↑X) ∧
      Tidy.Invoice n z'.old (fun i => i ∈ X) (24*X.card+8) ∧
      Flip.Encodes t (Spin.physical B) (switched s (Z++W)) ∧
      Upper.Kept (EchoingWithin (↑X) c.hidden (orderTag n z'.old).Known)
        true 0 c φ (twist (Z++W) π) q (signs (switched s (Z++W))) Q' A₁ ∧
      (∀ mk₀ : NR15.Chart.Marks F,
        (∀ t : S ⊆ S₀, NR15.Capture.Saved A' J ((layout t₀).restrict t)
          (reads (forestForm A A₀) (u₀.op D₀)) mk₀) →
        ∀ t : S' ⊆ S₀, NR15.Capture.Saved A' J' ((layout t₀).restrict t)
          (reads (forestForm C A₁) (u₀.op D')) mk₀) ∧
      Pivot.Ordered N H a b₀ M₀ packet (X.card+2)
        (call (wheel z V D p₀) N H a M₀ v ω) (wheel z' G x.notes x.mapAt,t) := by
  obtain ⟨W,h₀,h₁,h₂,h₃,w,b,x,y,r₀,r₁,r₂,ch,ins⟩ := ver.success win
  have lim : Pivot.Limited (orderTag n z.old) π (↑(NR53.Recovery.Mid.Fir.labels n answer))
      (24*(NR53.Recovery.Mid.Fir.labels n answer).card+8) := by
    intro ν β cut p v
    simpa using ver.cost win p v
  obtain ⟨r',φ,Z,q,Q',A₁,C,B,G,t,step,e,_,_,sh,ext,rgr,enc,marked₀,ord⟩ :=
    g.scan.playEchoPacket echo (labels_read n answer) h₃ h₀ (fun i m => (h₂ i m).1)
      ins r₀ r₁ r₂ ch lim bill
  obtain ⟨sub,units⟩ := g.seats.gone h₂
  obtain ⟨D',j,mod,res,fee⟩ := Parent.act g.scene g.bound sub step ext e.ok enc r₂ units r₁
  have eq : Z.toFinset = NR53.Recovery.Mid.Fir.labels n answer := by
    ext i
    rw [List.mem_toFinset,step.mask ch]
    exact ⟨And.right,fun k => ⟨ins k,k⟩⟩
  have nod := (List.nodup_append.mp step.nodup).1
  have len : Z.length = (NR53.Recovery.Mid.Fir.labels n answer).card := by rw [← eq,List.toFinset_card_of_nodup nod]
  rw [len,h₁] at ord
  have num := g.seats.count h₂ h₀
  rw [h₁] at num
  have lights : Fintype.card {i // switched s (Z++W) i = true} = Fintype.card {i // s i = true} := by
    have tt := (root_tight (g.scan.ok.tape.clean.build.good.sound.bound r₀).1 g.scan.ok.direct r₁ r₂).2
    exact Pivot.same_rows step.nodup (by
      simpa only [← step.balance,weight,List.map_append,List.sum_append] using tt)
  have invoice : Tidy.Invoice n (z.after answer.2.2 answer.2.1).old
      (fun i => i ∈ NR53.Recovery.Mid.Fir.labels n answer)
      (24*(NR53.Recovery.Mid.Fir.labels n answer).card+8) := by
    refine ⟨Z,fun i hi => List.mem_toFinset.mp (eq.symm ▸ hi),?_⟩
    intro cut touches
    exact lim rgr (fun k hk b => by
      obtain ⟨i,g,z⟩ := touches k hk b
      exact ⟨i,eq ▸ List.mem_toFinset.mpr g,z⟩)
  have sig := signal_of_reverse g.scene.build step r₂ (fun i b => (h₂ i b).1)
  have vis := g.scene.space.projected sig.separate sig.changes step.subset units
  refine ⟨D',_,_,r',φ,Z,W,q,Q',A₁,C,B,G,t,⟨g.seats.next h₂ step.subset,e,j,res⟩,
    mod,fee,sub,num,rfl,eq,nod,(fun i h => ((step.mask ch i).mp h).1),
    (fun i h => (h₂ i h).1),step.changes,lights,sh,rgr,invoice,enc,marked₀,?_,ord⟩
  intro mk₀ cert _
  exact Direct.saved_after g.bound j.2.1.valid sig mod (cert g.seats.sub) sub _ vis


end Day

end NR15.Root.Solo


