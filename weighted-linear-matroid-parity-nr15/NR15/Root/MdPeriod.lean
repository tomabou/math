import NR15.Root.MdDomain
import NR15.Root.MdZero
import NR15.Root.MdCap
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

structure Day (t₀ : Reprice.Task (Ordinary.Name p S₀) n)
    (A' : Mat F m₀ p) (w₀ : Fin p → ℤ) (dist : Prices m₀ h)
    (u₀ : Parent F I n k (mates (layout t₀))) (D₀ : I → Act F n)
    (J : Selection p) (S : Selection m₀) (log : Binder F) (j₀ N H a b₀ M₀ : ℕ)
    (z : Shelf F) (V : Grid F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (c : Upper (Fin n)) (r ρ : Fin n → Fin n) (π τ : Fin n → ℤ) (s : Fin n → Bool)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Form F (Fin n → F)) : Prop where
  seats : Seats t₀ S c s
  scan : Roll n N H a b₀ M₀ z V D p₀ c r ρ π τ s Q A₀ A
  bound : u₀.now c ρ π (signs s) log j₀ D₀
  scene : Scene A' w₀ dist J ((layout t₀).restrict seats.sub) c ρ π τ (signs s) Q A₀ A
    (u₀.op D₀) (u₀.charge c π)

def sealAt (z : Shelf F) (live : Mem Bool) : Mem Bool :=
  tab false z.width fun i => live i || z.board.2.1 i

def Clear (c : Upper (Fin n)) (π : Fin n → ℤ) (s : Fin n → Bool)
    (A : Form F (Fin n → F)) :=
  ∀ i ∉ remaining c s, π i = 0 ∧ A.val (axis F i) = 0

namespace Day
variable (g : Day t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀ z V D p₀ c r ρ π τ s Q A₀ A)
include g

theorem result :
    Nested.Result A' w₀ dist J ((layout t₀).restrict g.seats.sub) c Q τ A (u₀.due D₀) :=
  History.correct (Parent.historic g.bound) g.scene

theorem sealed (atLive : ∀ i : Fin n, live i.val = true ↔ i ∈ c.zone) :
    let R := remaining c s
    let m := sealAt z live
    Day t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀ (wash z m)
       (gone z.width V z.board.2.1 m) D p₀ c r ρ (zeroAt R π) (zeroAt R τ) s Q A₀
       (Nested.shut R A) ∧ Clear c (zeroAt R π) s (Nested.shut R A) := by
  let R := remaining c s
  have inside : c.zone ⊆ R := fun _ t => Or.inl t
  have bits (i : Fin n) : sealAt z live i.val = true ↔ i ∈ R := by
    rw [sealAt,tab_in _ _ (i.isLt.trans_eq g.scan.ok.width.symm),Bool.or_eq_true,
      g.scan.ok.values.color,atLive]
    rfl
  have log' := Parent.clear g.bound (c.hidden_subset.trans inside)
  refine ⟨⟨g.seats,g.scan.shut inside bits,log'.1,?_⟩,fun i q => ⟨?_,shut_out q⟩⟩
  · rw [log'.2]
    exact g.scene.shut (Parent.historic g.bound) inside g.seats.alive
  simp [zeroAt,q]

theorem trial {solve : Book.Solver F}
    (atLive : ∀ i : Fin n, live i.val = true ↔ i ∈ c.zone)
    (flags : ∀ i : Fin n, ξ i.val = (t₀.snd (t₀.name i)).val)
    (e : 0 < δ₀) (ok : Roof.Solves δ₀ solve R) :
    let x := wheel z V D p₀
    let v := inquiry x N H a b₀ M₀ (ids z live ξ) live
    Verified (orderTag n z.old) π c.zone s Q A₀ τ A (Fast.trial solve v) :=
  (g.scan.trialed (interface g.seats g.scan.ok atLive flags g.scene.outside) e ok).1

theorem success (ver : Verified (orderTag n z.old) π c.zone s Q A₀ τ A answer)
    (win : answer.1 = true) :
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
      Z.toFinset = X ∧ Z.Nodup ∧ c.Changed ρ φ Z ∧
      Weave.Shadow s z.old (switched s (Z++W)) z'.old ∧
      Regraded (orderTag n z.old) (orderTag n z'.old) 1 π (↑X) ∧
      Flip.Encodes t (Spin.physical B) (switched s (Z++W)) ∧
      Pivot.Ordered N H a b₀ M₀ (24*X.card+8) (X.card+2)
        (call (wheel z V D p₀) N H a M₀ v ω) (wheel z' G x.notes x.mapAt,t) := by
  obtain ⟨W,h₀,h₁,h₂,h₃,w,b,x,y,r₀,r₁,r₂,ch,ins⟩ := ver.success win
  have lim : Pivot.Limited (orderTag n z.old) π (↑(NR53.Recovery.Mid.Fir.labels n answer))
      (24*(NR53.Recovery.Mid.Fir.labels n answer).card+8) := by
    intro ν β cut p v
    simpa using ver.cost win p v
  obtain ⟨r',φ,Z,q,Q',A₁,C,B,G,t,step,e,_,_,sh,ext,rgr,enc,ord⟩ :=
    g.scan.act (labels_read n answer) h₃ h₀ (fun i m => (h₂ i m).1)
      ins r₀ r₁ r₂ ch lim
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
  exact ⟨D',_,_,r',φ,Z,W,q,Q',A₁,C,B,G,t,⟨g.seats.next h₂ step.subset,e,j,res⟩,
    mod,fee,sub,num,rfl,eq,nod,step.changes,sh,rgr,enc,ord⟩


theorem failure (ver : Verified (orderTag n z.old) π c.zone s Q A₀ τ A answer)
    (lost : answer.1 ≠ true) :
    ∃ K, Completed A' K S ∧ account w₀ dist K S 0 = account w₀ dist J S (u₀.due D₀) ∧
      VisibleEq ((layout t₀).restrict g.seats.sub) c J K ∧ Exhausted A' w₀ dist K S := by
  obtain ⟨K,c₀,fee,vis,ok⟩ := g.result
  refine ⟨K,c₀,fee,vis,?_⟩
  intro K' T tight
  by_contra ne
  let u := (layout t₀).restrict g.seats.sub
  have sub : u.removed T ⊆ visible c.zone s := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact visible_spec.mpr ⟨g.seats.left _, (g.seats.color _).2 j.property⟩
  have nt : (u.removed T).Nonempty := by
    obtain ⟨i,hi,hj⟩ := not_subset.mp (fun h => ne (Subset.antisymm tight.sub h))
    exact ⟨_,mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩⟩
  exact ver.failure lost _ sub nt ((ok T tight.sub).2 ⟨K',tight⟩)

end Day

end NR15.Root.Solo
